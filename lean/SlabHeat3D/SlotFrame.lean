import SlabHeat3D.RealSlotSums
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
variable {k : ℕ}
local notation "Frame" => GradeFrame (n:=n) (M:=M) hν hg he
local notation "O" => slotObservable hν hg he

def slotCoordinates (b : Frame k) (U : Matrix I I ℝ) (a : SlotArray J (2*k+4)) :
    Fin b.size → ℂ := fun i => (b.basis.repr (O U a) i:ℂ)

theorem slot_coordinates_lift (b : Frame k) (U : Matrix I I ℝ) (a : SlotArray J (2*k+4)) :
    frameLift hν hg he b (slotCoordinates hν hg he b U a)=
      Complex.ofRealCLM.compLpL 2 G (O U a).val :=
  frame_lift_repr hν hg he b (O U a)

theorem slot_frame_columns (hn : 0<n) (b : Frame k) (U A : Matrix I I ℝ) (h : A*U=1)
    (a : SlotArray J (2*k+4)) :
    (∑ i, b.basis.repr (O U a) i • frameColumn hν hg he b i)=
      ε • (O U (slotRaise A a) : Q (2*(k+1)+2)) := by
  have e := slot_projected_upper hν hg he hn U A h a
    (frame_polynomial_degree hν hg he b (O U a)) (frame_polynomial_value hν hg he b (O U a))
  rw [frame_polynomial_generator,map_sum] at e
  simp only [map_smul] at e
  apply Subtype.ext
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul]
  exact e

/-- Equality in the actual coefficient vector of the next real Gibbs basis. -/
theorem slot_frame_ascent (hn : 0<n) (b : Frame k) (c : Frame (k+1))
    (U A : Matrix I I ℝ) (h : A*U=1) (a : SlotArray J (2*k+4)) :
    frameAscent hν hg he b c (slotCoordinates hν hg he b U a)=
      ε • slotCoordinates hν hg he c U (slotRaise A a) := by
  funext j
  have e := congrArg (fun y => (c.basis.repr y j:ℂ)) (slot_frame_columns hν hg he hn b U A h a)
  simp only [map_sum,map_smul,Finsupp.finset_sum_apply,Finsupp.smul_apply,
    smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul] at e
  rw [frameAscent,ContinuousLinearMap.sum_apply,Finset.sum_apply,Pi.smul_apply,Complex.real_smul]
  exact e

end
end SlabHeat3D
