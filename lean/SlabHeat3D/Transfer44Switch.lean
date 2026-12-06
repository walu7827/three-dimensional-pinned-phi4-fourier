import SlabHeat3D.Opposite44Translations
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ

/-- Put the position block into each of the two exchanged positions
in the energy chart. Both copies use the very same finite shifts. -/
def switch44 (A : Mat) : Mat
  | .inl i,.inr j => A (.inl i) (.inl j)
  | .inr i,.inl j => A (.inl i) (.inl j)
  | _,_ => 0

def switchMode44 (t : SlabMode) (b : Bool) : SlabMode :=
  {t with output := b, input := !b
          coeff := fun x => if t.output=false ∧ t.input=false then t.coeff x else 0
          continuous := by split <;> first | exact t.continuous | exact continuous_const}

variable {ι : Type} [Fintype ι] (P : ι → SlabMode)

def switchTerms44 (z : ι × Bool) := switchMode44 (P z.1) z.2

theorem switch44_board : board44 (n:=n) (M:=M) (switchTerms44 P)=switch44 (board44 P) := by
  ext x y : 1
  have h (t : SlabMode) :
      (∑ b,modeMatrix (switchMode44 t b) x y)=
        switch44 (n:=n) (M:=M) (Matrix.of (modeMatrix t)) x y := by
    rcases t with ⟨o,i,d,e,f,c,h⟩
    cases o <;> cases i <;> cases x <;> cases y <;>
      simp [switchMode44,modeMatrix,modeStep,energyIndex,packetSite,packetMomentum,switch44]
  simp only [board44,slabQuantize,switchTerms44,Fintype.sum_prod_type,h]
  cases x <;> cases y <;> simp [switch44,slabQuantize]

theorem switch44_symbol : swaps44 (switchTerms44 P) := by
  intro x
  simp only [slabSymbol,Fintype.sum_prod_type,Fintype.sum_bool,switchTerms44]
  simp [modeSymbol,switchMode44,modeValue,modePhase]

/-- Read the momentum output on the same label as a position output.
This permutation does not act on the input or the propagation. -/
def moveRows44 (A : Mat) : Mat := fun i => A (Sum.swap i)

def moveMode44 (t : SlabMode) := {t with output := !t.output}

theorem move44_board : board44 (n:=n) (M:=M) (moveMode44 ∘ P)=moveRows44 (board44 P) := by
  ext x y : 1
  apply sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  generalize P i = z
  cases x <;> cases h : z.output <;>
    simp [modeMatrix,moveMode44,modeStep,packetSite,packetMomentum,h]

end
end SlabHeat3D.EulerSum
