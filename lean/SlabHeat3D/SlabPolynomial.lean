import SlabHeat3D.TransverseTranslation
import SlabHeat3D.PacketShiftCoefficient
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

/-- One matrix entry of one character of the three momentum variables.
R6 (51) uses a trigonometric coefficient in position. Only continuity
of that coefficient on the physical rows is needed for this step. -/
structure SlabMode where
  output : Bool
  input : Bool
  normal : ℤ
  first : ℤ
  second : ℤ
  coeff : ℝ → ℂ
  continuous : Continuous coeff

def energyIndex (j : Bool) (a : Site n M) : J :=
  if j then Sum.inr a else Sum.inl a

omit [NeZero M] in
theorem energy_index_read (j : Bool) (a : Site n M) :
    packetSite (energyIndex j a)=a ∧ packetMomentum (energyIndex j a)=j := by
  cases j <;> simp [energyIndex,packetSite,packetMomentum]

def modeStep (t : SlabMode) (n M : ℕ) [NeZero M] : Site n M :=
  ((t.normal:Fin (n+1)),(t.first:ZMod M),(t.second:ZMod M))

def modePhase (t : SlabMode) (y z : WaveCircle) :=
  fourier t.first y*fourier t.second z

def modeValue (t : SlabMode) (x : PacketPoint) :=
  t.coeff x.1*(fourier t.normal x.2.1*modePhase t x.2.2.1 x.2.2.2)

def modeSymbol (t : SlabMode) (x : PacketPoint) (i j : Bool) : ℂ :=
  if i=t.output then (if j=t.input then modeValue t x else 0) else 0

/-- Output-row quantization on the actual energy coordinates. All
shifts use addition in the finite periodic group, including the normal one. -/
def modeMatrix (t : SlabMode) (a b : J) : ℂ :=
  if packetMomentum a=t.output then
    if b=energyIndex t.input (packetSite a+modeStep t n M) then
      t.coeff (rowPosition (packetSite a).1) else 0
  else 0

theorem mode_matrix_action (t : SlabMode) (v : J → ℂ) (a : J) :
    (∑ b,modeMatrix t a b*v b)=
      if packetMomentum a=t.output then
        t.coeff (rowPosition (packetSite a).1)*v (energyIndex t.input (packetSite a+modeStep t n M))
      else 0 := by
  by_cases h : packetMomentum a=t.output <;> simp [modeMatrix,h,ite_mul]

variable {ι : Type*} [Fintype ι]

/-- A fixed finite family permits repeated shifts and all four matrix entries. -/
def slabSymbol (P : ι → SlabMode) (x : PacketPoint) (i j : Bool) := ∑ l,modeSymbol (P l) x i j

def slabQuantize (P : ι → SlabMode) (a b : J) := ∑ l,modeMatrix (P l) a b

theorem slab_quantize_action (P : ι → SlabMode) (v : J → ℂ) (a : J) :
    (∑ b,slabQuantize P a b*v b)=∑ l,∑ b,modeMatrix (P l) a b*v b := by
  simp only [slabQuantize,sum_mul]
  rw [sum_comm]

theorem slab_symbol_continuous (P : ι → SlabMode) (i j : Bool) :
    Continuous (fun x => slabSymbol P x i j) := by
  apply continuous_finset_sum
  intro l _
  unfold modeSymbol
  split
  · split
    · have := (P l).continuous
      unfold modeValue modePhase
      fun_prop
    · exact continuous_const
  · exact continuous_const

end
end SlabHeat3D
