import SlabHeat3D.ModeSymmetries
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

/-- The physical reflection acts on the normal wave number alone. -/
def MirrorOddSymbol (a : PacketPoint → ℂ) : Prop :=
  ∀ x,x.1 ∈ Icc (0:ℝ) 1 → a (reflectWave x)= -a x

private theorem polar_flip (s i : Bool) :
    energyPolar (!s) i=conj (energyPolar s i) := by
  cases s <;> cases i <;> simp [energyPolar]

theorem branch_matrix_transpose (a : PacketPoint → ℂ) (x : PacketPoint) (i j : Bool) :
    branchMatrix a (reverseWave x) j i=branchMatrix a x i j := by
  have e (s : Bool) : branchAmplitude a (reverseWave x) (!s)=branchAmplitude a x s := by
    cases s <;> simp [branchAmplitude,reverseWave]
  unfold branchMatrix polarSymbol
  let flip : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
  rw [←Equiv.sum_comp flip (fun s =>
    branchAmplitude a (reverseWave x) s*energyPolar s j*conj (energyPolar s i))]
  apply sum_congr rfl
  intro s _
  change branchAmplitude a (reverseWave x) (!s)*energyPolar (!s) j*conj (energyPolar (!s) i)=_
  rw [e,polar_flip,polar_flip,starRingEnd_self_apply]
  ring

theorem branch_matrix_reflect {a : PacketPoint → ℂ} (ha : MirrorOddSymbol a)
    (x : PacketPoint) (hx : x.1 ∈ Icc (0:ℝ) 1) (i j : Bool) :
    -branchMatrix a (reflectWave x) i j=branchMatrix a x i j := by
  have e (s : Bool) : branchAmplitude a (reflectWave x) s= -branchAmplitude a x s := by
    cases s
    · exact ha (reverseWave x) hx
    · exact ha x hx
  simp [branchMatrix,polarSymbol,e]

variable {ι : Type*} [Fintype ι]

theorem transpose_branch_symbol (T : ι → ScalarMode) (x : PacketPoint) :
    slabSymbol (transposeMode ∘ branchPolynomial T) x=slabSymbol (branchPolynomial T) x := by
  funext i j
  have e : slabSymbol (transposeMode ∘ branchPolynomial T) x i j=
      slabSymbol (branchPolynomial T) (reverseWave x) j i := by
    simp only [slabSymbol,Function.comp_apply,transpose_mode_symbol]
  rw [e,branch_polynomial_symbol,branch_polynomial_symbol,branch_matrix_transpose]

theorem mirror_branch_symbol (T : ι → ScalarMode) (ha : MirrorOddSymbol (scalarPolynomial T))
    (x : PacketPoint) (hx : x.1 ∈ Icc (0:ℝ) 1) :
    slabSymbol (oddMirrorMode ∘ branchPolynomial T) x=slabSymbol (branchPolynomial T) x := by
  funext i j
  have e : slabSymbol (oddMirrorMode ∘ branchPolynomial T) x i j=
      -slabSymbol (branchPolynomial T) (reflectWave x) i j := by
    simp only [slabSymbol,Function.comp_apply,odd_mirror_mode_symbol,sum_neg_distrib]
  rw [e,branch_polynomial_symbol,branch_polynomial_symbol,branch_matrix_reflect ha x hx]

end
end SlabHeat3D
