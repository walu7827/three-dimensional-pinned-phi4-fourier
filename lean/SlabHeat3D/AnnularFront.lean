import SlabHeat3D.LayerAnnulusBudget
import SlabHeat3D.FourPaths
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem transfer_growth {Q K : ℝ} (hq : 1≤Q) (V : ℕ → ℂ) (R : ℕ)
    (sm : frontBudget Q V (R+1)≤1/2) {b q : ℂ} (bk : ‖b‖≤K)
    (nz : q≠0) (lo : ‖q⁻¹‖≤Q) (hi : ‖q‖≤Q) (r : ℕ) (hr : r≤R+1) :
    ‖leftTransfer (contrastSymbol V q) b (r+1)‖≤2*(1+K)*(1+r)*Q^r := by
  have kp := (norm_nonneg _).trans bk
  have qp := zero_lt_one.trans_le hq
  have small : weightedLayerMass V (R+1)≤1/2 := by
    apply le_trans _ sm
    apply sum_le_sum; intro j _
    unfold layerCost
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq)) (norm_nonneg _)
  have aux (w : ℂ) (wn : w≠0) (wh : ‖w‖≤1) (wl : ‖w⁻¹‖≤Q) :
      ‖leftTransfer (contrastSymbol V w) b (r+1)‖≤2*(1+K)*(1+r)*Q^r := by
    have k : ‖b*w‖≤K := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) wh).trans bk
    have e := (small_layer_transfer (contrastSymbol V w) b w wn wh R V
      (fun j _ => by simp [contrastSymbol]) k small).1 r hr
    have t := mul_le_mul e (pow_le_pow_left₀ (norm_nonneg _) wl r) (by positivity) (by positivity)
    rw [←norm_pow,←norm_mul,scaledTransfer,mul_right_comm,inv_pow,mul_inv_cancel₀ (pow_ne_zero r wn),one_mul] at t
    exact t
  rcases le_total ‖q‖ 1 with h|h
  · exact aux q nz h lo
  have eq : contrastSymbol V q=contrastSymbol V q⁻¹ := by
    funext j; simp only [contrastSymbol,inv_inv,add_comm q q⁻¹]
  rw [eq]
  exact aux _ (inv_ne_zero nz) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h) (by rwa [inv_inv])

/-- Grow the unscaled transfer using the smaller root, then pay for
both powers in the finite reflection sums with the front moment. -/
theorem annular_front_error {Q K : ℝ} (hq : 1≤Q) (V : ℕ → ℂ) (R : ℕ)
    (sm : frontBudget Q V (R+1)≤1/2) {b q : ℂ} (bk : ‖b‖≤K)
    (nz : q≠0) (lo : ‖q⁻¹‖≤Q) (hi : ‖q‖≤Q) (s : ℕ) (hs : s≤R+1) :
    let D := 2*(1+K)*frontBudget Q V (R+1)
    ‖frontA V b q s-(1-b*q)‖≤D ∧ ‖frontB V b q s-(b*q-q^2)‖≤D := by
  have kp := (norm_nonneg _).trans bk
  have qp := zero_lt_one.trans_le hq
  let u := leftTransfer (contrastSymbol V q) b
  have bound (f : ℕ → ℂ) (hf : ∀ r,‖f r‖≤Q^(r+1)) :
      ‖∑ r ∈ range s,V r*u (r+1)*f r‖≤2*(1+K)*frontBudget Q V (R+1) := by
    apply (norm_sum_le _ _).trans
    unfold frontBudget
    rw [mul_sum]
    apply (sum_le_sum_of_subset_of_nonneg (range_mono hs) (fun _ _ _ => norm_nonneg _)).trans
    apply sum_le_sum; intro r hr
    have g := transfer_growth hq V R sm bk nz lo hi r (mem_range.mp hr).le
    rw [norm_mul,norm_mul]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left g (norm_nonneg (V r))) (hf r)
      (norm_nonneg _) (by positivity)).trans
    have pow : Q^r*Q^(r+1)≤Q^(2*r+2) := by
      rw [←pow_add]; exact pow_le_pow_right₀ hq (by omega)
    unfold layerCost
    nlinarith only [mul_le_mul_of_nonneg_left pow
      (show 0≤2*(1+K)*(1+(r:ℝ))*‖V r‖ by positivity)]
  obtain ⟨a,c⟩ := finite_reflection_amplitudes (contrastSymbol V q) b q nz s
  have v (r) : contrastSymbol V q r-(q+q⁻¹)=V r := by simp [contrastSymbol]
  constructor
  · rw [frontA,a,add_sub_cancel_left]
    simp_rw [v]
    exact bound (fun r => q^(r+1)) (fun r => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hi _)
  · rw [frontB,c,sub_right_comm,sub_self,zero_sub,norm_neg]
    simp_rw [v,mul_assoc _ q ((q⁻¹)^_)]
    apply bound (fun r => q*(q⁻¹)^r)
    intro r
    rw [norm_mul,norm_pow,pow_succ']
    exact mul_le_mul hi (pow_le_pow_left₀ (norm_nonneg _) lo r) (by positivity) qp.le

end
end SlabHeat3D
