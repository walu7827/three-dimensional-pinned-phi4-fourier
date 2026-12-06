import SlabHeat3D.Cross148Labels
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Four" => Fin 4 → J

local notation "Rows" => S → J → ℂ

/-- The two groups of free rows in R17 §2. Keep the original order
of the four labels when taking the Hilbert–Schmidt norm. -/
def attachCross148 (E : S → S → ℂ) (P Y Z : Rows) : ComplexSlots J 4 :=
  let B := rowJoin E (fun b l => stack44 P P l b)
  let D := rowJoin (fun b i => B i b) (fun b i => stack44 Y Z i b)
  fun x => D (x 0,x 1) (x 2,x 3)

theorem attachCross148_point (E : S → S → ℂ) (P Y Z : Rows) (x : Four) :
    attachCross148 E P Y Z x=
      ∑ i,∑ l,E i l*(P l (x 0)*P l (x 1)*Y i (x 2)*Z i (x 3)) := by
  simp only [attachCross148,rowJoin,stack44,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem attachCross148_size (E : S → S → ℂ) {P Y Z : Rows} {K : ℝ}
    (k : 0≤K) (p : ReturnFrame P K) (y : ReturnFrame Y K) (z : ReturnFrame Z K) :
    cLength (attachCross148 E P Y Z)≤K*K*(K*K*rowHS E) := by
  have a := row_join_hs E (mul_nonneg k k)
    (return_frame_flip (mul_nonneg k k) (stack44_frame k k p p))
  let B := rowJoin E (fun b l => stack44 P P l b)
  have d : rowHS (rowJoin (fun b i => B i b) (fun b i => stack44 Y Z i b))≤K*K*(K*K*rowHS E) := by
    apply (row_join_hs _ (mul_nonneg k k)
      (return_frame_flip (mul_nonneg k k) (stack44_frame k k y z))).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg k k)
    rw [row_hs_flip]
    exact a
  rw [rowHS,cLength,cMass,←Equiv.sum_comp (split44 J)] at d
  exact d

end
end SlabHeat3D.EulerSum
