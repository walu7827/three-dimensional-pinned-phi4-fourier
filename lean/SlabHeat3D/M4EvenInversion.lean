import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# M4: Fourier inversion for an even extension (the scalar core of the frequency isometry)

If `h` is continuous with `|h(t)|≤Ke^{-σ|t|}`, and `φ(ξ)=∫_0^∞cos(ξt)h(t)dt` is integrable, then
`∫_ℝφ=πh(0)`: Fourier inversion at `0` for `t↦h(|t|)`, whose transform is `w↦2φ(2πw)`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter Real
open scoped Topology FourierTransform

noncomputable section

/-- `e^{-σ|t|}≤C(1+t²)^{-1}` with `C=2max(1,2/σ²)`. -/
theorem exp_neg_abs_le {σ : ℝ} (hσ : 0<σ) (t : ℝ) :
    Real.exp (-σ*|t|) ≤ 2*max 1 (2/σ^2)*(1+t^2)⁻¹ := by
  have hx : 0 ≤ σ*|t| := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have hM : 1 ≤ max 1 (2/σ^2) := le_max_left _ _
  have hM2 : 2/σ^2 ≤ max 1 (2/σ^2) := le_max_right _ _
  have h1 : 0<1+t^2 := by positivity
  have he := Real.exp_pos (σ*|t|)
  have ht2 : t^2=|t|^2 := (sq_abs t).symm
  have key : 1+t^2 ≤ 2*max 1 (2/σ^2)*Real.exp (σ*|t|) := by
    have a1 : 1 ≤ Real.exp (σ*|t|) := by nlinarith
    have a2 : σ^2*t^2/2 ≤ Real.exp (σ*|t|) := by rw [ht2]; nlinarith
    have a3 : t^2 ≤ 2/σ^2*Real.exp (σ*|t|) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ he h1]
  linarith

/-- **Fourier inversion for the even extension.** -/
theorem even_inversion {h : ℝ → ℝ} (hc : Continuous h) {K σ : ℝ} (hσ : 0<σ)
    (hK : ∀ t,0 ≤ t → |h t| ≤ K*Real.exp (-σ*t))
    (hφ : Integrable fun ξ : ℝ => ∫ t in Ioi 0,Real.cos (ξ*t)*h t) :
    ∫ ξ : ℝ,(∫ t in Ioi 0,Real.cos (ξ*t)*h t)=π*h 0 := by
  set φ := fun ξ : ℝ => ∫ t in Ioi 0,Real.cos (ξ*t)*h t with hφdef
  set f : ℝ → ℂ := fun t => ((h |t| : ℝ) : ℂ) with hfdef
  have hfc : Continuous f := Complex.continuous_ofReal.comp (hc.comp continuous_abs)
  have hhb : ∀ t,abs (h |t|) ≤ K*(2*max 1 (2/σ^2)*(1+t^2)⁻¹) := by
    intro t
    have hK0 : 0 ≤ K := by
      have := (abs_nonneg _).trans (hK 0 le_rfl); simp at this; exact this
    exact (hK |t| (abs_nonneg t)).trans (mul_le_mul_of_nonneg_left (exp_neg_abs_le hσ t) hK0)
  have hbint : Integrable fun t : ℝ => K*(2*max 1 (2/σ^2)*(1+t^2)⁻¹) :=
    (integrable_inv_one_add_sq.const_mul _).const_mul _
  have hfi : Integrable f := by
    refine hbint.mono' hfc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    simp only [hfdef,Complex.norm_real,Real.norm_eq_abs]; exact hhb t
  -- integrability of the real and imaginary parts
  have hpart : ∀ g : ℝ → ℝ,Continuous g → (∀ t,|g t| ≤ 1) → Integrable fun t => g t*h |t| := by
    intro g hg hg1
    refine hbint.mono' (hg.mul (hc.comp continuous_abs)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    calc (|g t|)*abs (h |t|) ≤ 1*abs (h |t|) := mul_le_mul_of_nonneg_right (hg1 t) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hhb t
  have hF : ∀ w,𝓕 f w=((2*φ (2*π*w) : ℝ) : ℂ) := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hpt : ∀ t : ℝ,Complex.exp (↑(-2*π*t*w)*Complex.I) • f t=
        ((Real.cos (2*π*w*t)*h |t| : ℝ) : ℂ)+((-(Real.sin (2*π*w*t)*h |t|)) : ℝ)*Complex.I := by
      intro t
      rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,smul_eq_mul]
      simp only [hfdef,Complex.ofReal_mul,Complex.ofReal_neg]
      rw [show -2*π*t*w=-(2*π*w*t) by ring,Real.cos_neg,Real.sin_neg]
      push_cast; ring
    simp_rw [hpt]
    have ic := hpart (fun t => Real.cos (2*π*w*t)) (by fun_prop) (fun t => Real.abs_cos_le_one _)
    have is := (hpart (fun t => Real.sin (2*π*w*t)) (by fun_prop) (fun t => Real.abs_sin_le_one _)).neg
    have is' : Integrable (fun t => -(Real.sin (2*π*w*t)*h |t|)) := is
    rw [integral_add ic.ofReal (is'.ofReal.mul_const _)]
    have hm : ∫ a : ℝ,((-(Real.sin (2*π*w*a)*h |a|) : ℝ) : ℂ)*Complex.I=
        (∫ a : ℝ,((-(Real.sin (2*π*w*a)*h |a|) : ℝ) : ℂ))*Complex.I :=
      MeasureTheory.integral_mul_const _ _
    rw [hm,integral_complex_ofReal,integral_complex_ofReal]
    -- the odd part vanishes
    have hodd : ∫ t : ℝ,-(Real.sin (2*π*w*t)*h |t|)=0 := by
      set g : ℝ → ℝ := fun t => Real.sin (2*π*w*t)*h |t|
      have e := integral_neg_eq_self g volume
      have hg : ∀ t,g (-t)=-g t := by
        intro t; simp only [g,mul_neg,Real.sin_neg,abs_neg,neg_mul]
      simp only [hg,integral_neg] at e
      have : ∫ t,g t=0 := by linarith
      show ∫ t,-g t=0
      rw [integral_neg,this,neg_zero]
    -- the even part
    have heven : ∫ t : ℝ,Real.cos (2*π*w*t)*h |t|=2*φ (2*π*w) := by
      have e := integral_comp_abs (f:=fun t => Real.cos (2*π*w*t)*h t)
      have hcabs : ∀ t : ℝ,Real.cos (2*π*w*|t|)=Real.cos (2*π*w*t) := by
        intro t; rcases abs_choice t with h' | h' <;> rw [h']
        rw [show 2*π*w*-t=-(2*π*w*t) by ring,Real.cos_neg]
      simp only [hcabs] at e
      rw [e]
    rw [hodd,heven]; simp
  have hFi : Integrable (𝓕 f) := by
    have : 𝓕 f=fun w => ((2*φ (2*π*w) : ℝ) : ℂ) := funext hF
    rw [this]
    exact ((hφ.comp_mul_left' (by positivity : (2*π:ℝ) ≠ 0)).const_mul 2).ofReal
  have hinv := hfi.fourierInv_fourier_eq hFi hfc.continuousAt (v:=0)
  rw [fourierInv_eq] at hinv
  simp only [inner_zero_right,AddChar.map_zero_eq_one,one_smul,hF] at hinv
  simp only [integral_complex_ofReal] at hinv
  have h2 : ∫ w : ℝ,2*φ (2*π*w)=h 0 := by
    have := hinv; simp only [hfdef,abs_zero] at this; exact_mod_cast this
  rw [integral_const_mul,Measure.integral_comp_mul_left] at h2
  have hπ : (0:ℝ)<π := Real.pi_pos
  rw [abs_of_pos (by positivity : (0:ℝ)<(2*π)⁻¹),smul_eq_mul] at h2
  field_simp at h2
  linarith

end
end SlabHeat3D
