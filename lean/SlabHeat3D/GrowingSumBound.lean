import SlabHeat3D.GrowingStepBound
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter Asymptotics

def densityConstant (c H : ℝ) :=
  layerFactor c 1*H+3*(∑' i,growingMajorant c H i)+1

theorem density_constant_pos (c : ℝ) {H : ℝ} (hp : 1≤H) : 0<densityConstant c H := by
  have p := zero_le_one.trans hp
  have a : 0≤∑' i,growingMajorant c H i := tsum_nonneg (growing_majorant_nonneg c p)
  have b := layer_factor_pos c 1
  unfold densityConstant
  positivity

/-- Substitute the actual windows throughout the single sum (184).
The resulting constant is independent of the first weight as well. -/
theorem growing_sum_bound (B c : ℝ) {H : ℝ} (hp : 1≤H) :
    ∀ᶠ n : ℕ in atTop,∀ ε a d : ℝ,0≤ε → ε*Real.sqrt n≤H → 0≤a → 0≤d →
      macroSumCost c ε (growingWindows B n) a d (windowCount n+1)≤
        densityConstant c H*(a+d/Real.sqrt n) := by
  filter_upwards [eventually_gt_atTop 0,
    (last_ratio_zero c H).eventually (gt_mem_nhds zero_lt_one)] with n hn last
  intro ε a d he scale ha hd
  let z := d/Real.sqrt n
  have zp : 0≤z := by unfold z; positivity
  have h := zero_lt_one.trans_le hp
  have t := (growing_majorant_summable c hp).sum_le_tsum (range (windowCount n))
    (fun i _ => growing_majorant_nonneg c h.le i)
  have first : layerFactor c 1*ε*d≤layerFactor c 1*H*(a+z) := by
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((scaled_first_weight hn scale hd).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) h.le)) (layer_factor_pos _ _).le
  have tail := (growing_last_term B c hn he h scale hd).trans
    ((mul_le_of_le_one_right zp last.le).trans (le_add_of_nonneg_left ha))
  rw [macroSumCost,Nat.add_sub_cancel,densityConstant,add_mul,add_mul,one_mul]
  apply add_le_add (add_le_add first _) tail
  apply (sum_le_sum (fun i _ => growing_step_bound B c hn he hp scale ha hd i)).trans
  rw [←Finset.sum_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left t (by norm_num)) (add_nonneg ha zp)

theorem growing_schedule {B : ℝ} (hb : 0<B) :
    ∀ᶠ n : ℕ in atTop,∀ w : ℝ → ℂ,
      MemLp w 2 (volume.restrict (Icc (0:ℝ) (B*n))) →
      SourceSchedule (growingWindows B n) w ((B+1)*n) (windowCount n+1) := by
  filter_upwards [eventually_gt_atTop 0,growing_durations B] with n hn dur
  intro w hw
  refine ⟨Nat.succ_pos _,by rw [growingWindows]; positivity,hw,dur,growing_antitone B n _,?_⟩
  have t := growing_total B n (windowCount n)
  rw [sum_erase_eq_sub (mem_range.mpr (Nat.succ_pos _)),growingWindows] at t
  linarith

end
end SlabHeat3D
