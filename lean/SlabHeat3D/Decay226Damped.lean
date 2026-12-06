import SlabHeat3D.Decay226Data
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

variable {a c ℓ δ : ℝ} {l K : ℕ}

/-- Each damped step contributes exp(-ρ^h) after the square root. -/
theorem damped_step226 (ap : 0<a) (cp : 0<c) {N L : ℕ → ℝ}
    (pos : ∀ i,0≤L i) (step : step226 l K a c N L) (h : ℕ) :
    Real.sqrt (L (K+h+1))≤Real.sqrt (L (K+h))*Real.sqrt (2*c)*
      Real.exp (-(windowExponent h/2)) := by
  let j := degree226 l (K+h+1)
  have jp : 0<j := degree_pos226 ..
  let r := Real.exp (windowExponent h)
  have rp : 0<r := Real.exp_pos _
  have b := (step (K+h)).1
  rw [damp221] at b
  change L (K+h+1)≤L (K+h)/(1+(a+j*r)/(2*(c*j))) at b
  have d : r/(2*c)≤1+(a+j*r)/(2*(c*j)) := by
    field_simp
    nlinarith
  have e := b.trans (div_le_div_of_nonneg_left (pos _) (by positivity : 0<r/(2*c)) d)
  rw [div_div_eq_mul_div] at e
  rw [Real.exp_neg,Real.exp_half,←Real.sqrt_mul (pos _),←div_eq_mul_inv,
    ←Real.sqrt_div (mul_nonneg (pos _) (by positivity : 0≤2*c))]
  exact Real.sqrt_le_sqrt e

theorem damped226 (ap : 0<a) (cp : 0<c) {N L : ℕ → ℝ}
    (pos : ∀ i,0≤L i) (step : step226 l K a c N L) (h : ℕ) :
    Real.sqrt (L (K+h))≤Real.sqrt (L K)*Real.sqrt (2*c)^h*
      Real.exp (-(windowTotal h/2)) := by
  induction h with
  | zero => simp [windowTotal]
  | succ h ih =>
    refine (damped_step226 ap cp pos step h).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ih
      (Real.sqrt_nonneg _)) (Real.exp_pos _).le).trans_eq ?_
    rw [window_total_step,add_div,neg_add,Real.exp_add,pow_succ]
    ring

end
end SlabHeat3D.EulerSum
