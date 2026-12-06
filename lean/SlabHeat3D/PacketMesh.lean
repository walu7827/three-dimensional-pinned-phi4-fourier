import SlabHeat3D.PacketWidth
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Interval
variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "W" => packetWidth n
local notation "L" => ((n:ℝ)+1)

private theorem packet_cell_error {f : ℝ → ℝ} (hf : Continuous f) {D : ℝ} (hd : 0≤D)
    (h : ∀ x y,|f x-f y|≤D*|x-y|) {a b : ℝ} (ab : a≤b) :
    |(b-a)*f a-(∫ x in a..b,f x)|≤D*(b-a)^2 := by
  have i := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=a) (b:=b) (f:=fun x => f a-f x) (C:=D*(b-a)) (by
      intro x hx
      rw [uIoc_of_le ab] at hx
      rw [Real.norm_eq_abs]
      apply (h a x).trans
      apply mul_le_mul_of_nonneg_left _ hd
      rw [abs_of_nonpos (sub_nonpos.mpr hx.1.le)]
      linarith [hx.2])
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ab),mul_assoc,←sq] at i
  exact i

theorem packet_mesh_error {f : ℝ → ℝ} (hf : Continuous f) {D : ℝ} (hd : 0≤D)
    (h : ∀ x y,|f x-f y|≤D*|x-y|) (hn : 0<n) (b : ℝ) :
    |(∑ r : N,f (((r.val:ℝ)-b)/W)/W)-
      (∫ x in (-b/W)..((L-b)/W),f x)|≤D*(L/W^2) := by
  let a := fun r : ℕ => ((r:ℝ)-b)/W
  have w := packet_width_pos hn
  have e (r : ℕ) : a (r+1)-a r=1/W := by unfold a; push_cast; ring
  have t := intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=n+1)
    (fun _ _ => hf.intervalIntegrable (μ:=volume) _ _)
  rw [←Fin.sum_univ_eq_sum_range,show a 0= -b/W by simp [a],
    show a (n+1)=(L-b)/W by simp [a] ] at t
  rw [←t,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g:=fun _ => D*(1/W)^2) (fun r _ => ?_)).trans_eq
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  · have q := packet_cell_error hf hd h (a:=a r.val) (b:=a (r.val+1))
      (sub_nonneg.mp (by rw [e]; positivity))
    rw [e,one_div,inv_mul_eq_div] at q
    simpa only [one_div] using q

/-- Along every interior sequence the finite interval exhausts the
real line in the packet coordinates. The total mesh error is O(N/w²). -/
theorem packet_mesh_limit {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f)
    {D : ℝ} (hd : 0≤D) (h : ∀ x y,|f x-f y|≤D*|x-y|)
    {b : ℕ → ℝ} {X : ℝ} (hx : X ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n => b n/((n:ℝ)+1)) atTop (𝓝 X)) :
    Tendsto (fun n => ∑ r : Fin (n+1),f (((r.val:ℝ)-b n)/packetWidth n)/packetWidth n)
      atTop (𝓝 (∫ x,f x)) := by
  have l : Tendsto (fun n => -b n/packetWidth n) atTop atBot := by
    apply (tendsto_neg_atTop_atBot.comp (Tendsto.pos_mul_atTop hx.1 hb packet_span_top)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have w := packet_width_pos hn
    simp only [Function.comp_apply]
    field_simp
  have r : Tendsto (fun n : ℕ => (((n:ℝ)+1)-b n)/packetWidth n) atTop atTop := by
    apply (Tendsto.pos_mul_atTop (sub_pos.mpr hx.2) (hb.const_sub 1) packet_span_top).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have w := packet_width_pos hn
    field_simp
  have a := intervalIntegral_tendsto_integral hi l r
  have q := packet_mesh_cost.const_mul D
  rw [mul_zero] at q
  have z : Tendsto (fun n : ℕ => (∑ r : Fin (n+1),f (((r.val:ℝ)-b n)/packetWidth n)/packetWidth n)-
      (∫ x in (-b n/packetWidth n)..((((n:ℝ)+1)-b n)/packetWidth n),f x)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ q
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs]
    exact packet_mesh_error hf hd h hn _
  simpa only [sub_add_cancel,zero_add] using z.add a

end
end SlabHeat3D
