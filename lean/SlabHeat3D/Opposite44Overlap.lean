import SlabHeat3D.Opposite44Local
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

variable {α : Type} [Fintype α]

/-- This absolute overlap dominates every diagonal weight of modulus
at most one, even if it is chosen after seeing the two packets. -/
def overlap44 (u v : α → ℂ) := ∑ i,‖u i‖*‖v i‖

theorem overlap44_nonneg (u v : α → ℂ) : 0≤overlap44 u v :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem overlap44_bound (u v : α → ℂ) : overlap44 u v≤cLength u*cLength v :=
  Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem overlap44_replace (u w v : α → ℂ) (c : ℂ) :
    overlap44 u v≤cLength (u-c • w)*cLength v+‖c‖*overlap44 w v := by
  refine le_trans ?_ (add_le_add (overlap44_bound _ _) le_rfl)
  unfold overlap44
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←mul_assoc,←add_mul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,←norm_mul c (w i)]
  exact mul_le_mul_of_nonneg_right (norm_le_norm_sub_add (u i) (c*w i)) (norm_nonneg (v i))

theorem overlap44_distance (u v : J → ℂ) (x y : ℝ) :
    |x-y| *overlap44 u v≤cLength (distance44 x u)*cLength v+
      cLength u*cLength (distance44 y v) := by
  refine le_trans ?_ (add_le_add (overlap44_bound _ _) (overlap44_bound _ _))
  unfold overlap44
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  let r := rowPosition (packetSite i).1
  have h : |x-y|≤|r-x|+|r-y| := by
    rw [abs_sub_comm r x]
    exact abs_sub_le x r y
  simp only [distance44,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg (u i)) (norm_nonneg (v i)))).trans_eq
    (by unfold r; ring)

end
end SlabHeat3D.EulerSum
