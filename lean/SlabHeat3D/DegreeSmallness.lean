import SlabHeat3D.CutoffGrowth
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter Asymptotics

theorem sqrt_nat_exp {n : ℕ} (hn : 0<n) :
    Real.sqrt n=Real.exp (Real.log n/2) := by
  rw [Real.exp_half,Real.exp_log (by positivity : (0:ℝ)<n)]

theorem log_discount {f : ℕ → ℝ}
    (hf : f =o[atTop] (fun n => Real.log n)) {δ : ℝ} (hp : 0<δ) :
    Tendsto (fun n : ℕ => Real.exp (f n-δ*Real.log n)) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  have t := tendsto_neg_atTop_atBot.comp (natural_log_top.const_mul_atTop (half_pos hp))
  apply tendsto_atBot_mono' atTop _ t
  filter_upwards [isLittleO_iff.mp hf (half_pos hp),
    natural_log_top.eventually (eventually_ge_atTop 0)] with n e h
  change f n-δ*Real.log n≤ -(δ/2*Real.log n)
  simp only [Real.norm_eq_abs,abs_of_nonneg h] at e
  linarith [le_abs_self (f n)]

/-- R21 §2 applied at J=2k+4. Only the bound ε √n ≤ H
from the prescribed kinetic scaling is used. -/
theorem growing_degree_small {C H : ℝ} (hc : 0≤C)  :
    ∀ᶠ n : ℕ in atTop,∀ ε : ℝ,0≤ε → ε*Real.sqrt n≤H →
      ε*Real.exp (C*(((2*(windowCount n+1)+4:ℕ):ℝ)+1)^4)≤1/10 := by
  have t := (log_discount (cutoff_little_o 4 (C*3^4)) (by norm_num : (0:ℝ)<1/2)).const_mul H
  rw [mul_zero] at t
  filter_upwards [eventually_gt_atTop 0,t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/10))]
    with n hn h
  intro ε he scale
  let x := C*3^4*((windowCount n:ℝ)+3)^4
  have e : C*(((2*(windowCount n+1)+4:ℕ):ℝ)+1)^4≤x := by
    unfold x
    rw [mul_assoc,←mul_pow]
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hc
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e) he).trans
  have q : Real.sqrt n*Real.exp (x-1/2*Real.log n)=Real.exp x := by
    rw [sqrt_nat_exp hn,←Real.exp_add]
    congr 1; ring
  rw [←q,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right scale (Real.exp_pos _).le).trans (le_of_lt h)

theorem growing_coupling_small {E : ℝ} (ep : 0<E) (H : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ ε : ℝ,ε*Real.sqrt n≤H → ε≤E := by
  have t : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,t.eventually (eventually_ge_atTop (H/E))] with n hn h
  intro ε e
  exact le_of_mul_le_mul_right (e.trans (by
    have := (div_le_iff₀ ep).mp h
    linarith)) (by positivity : 0<Real.sqrt n)

end
end SlabHeat3D
