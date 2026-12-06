import SlabHeat3D.Read192Product
import SlabHeat3D.ShortCovariance
import SlabHeat3D.TwoLegBound
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

omit [NeZero M] in
theorem chart_near192 {B : Mat} {r : ℕ} (h : range192 r B) :
    near192 site192 site192 r (shortChart B) := by
  intro i j far
  rw [short_chart_entry]
  cases i <;> cases j
  · exact h _ _ far
  · rfl
  · rfl
  · rename_i i j
    have ne : i≠j := by rintro rfl; simp [site192,slab_steps_self] at far
    simp [chartEntry,ne]

theorem chart_error192 {A B : Mat} {δ : ℝ} (hd : 0≤δ) (e : ‖A-B‖≤δ) :
    ‖shortChart A-shortChart B‖≤δ := by
  apply op192 hd
  intro x
  simp only [Fintype.sum_sum_type,Matrix.sub_apply,short_chart_entry,chartEntry,
    sub_self,zero_mul,sum_const_zero,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
  exact (array192 e (fun i => x (.inl i))).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))

theorem chart_norm192 : ‖shortChart U‖≤forwardCost ν 1 := by
  apply op192 (zero_le_one.trans (forward_cost_one zero_le_one))
  intro x
  simp_rw [short_chart_entry]
  exact physical_chart_bound p zero_le_one a s x

theorem chart_inverse_norm192 : ‖shortChart U⁻¹‖≤1+1/ν := by
  apply op192 (by positivity)
  intro x
  simp_rw [short_chart_entry]
  exact inverse_chart_bound p zero_le_one a s x

end
end SlabHeat3D.EulerSum
