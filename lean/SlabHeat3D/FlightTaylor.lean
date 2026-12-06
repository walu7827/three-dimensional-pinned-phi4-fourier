import SlabHeat3D.PhysicalFlight
import Mathlib.Analysis.Complex.RemovableSingularity
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/- R6 (47). Write the Taylor remainder as a squared increment times
a smooth coefficient, including at zero increment. Divided differences
of cosine remove the apparent singularity there. -/
private def cosSlope (k h : ℝ) := (dslope Complex.cos k h).re
private def cosSecond (k h : ℝ) := (dslope (dslope Complex.cos k) k h).re

private theorem entire_slope {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℂ) :
    Differentiable ℂ (dslope f k) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hf.differentiableOn)

private theorem cos_slope_smooth (k : ℝ) : ContDiff ℝ ∞ (cosSlope k) ∧
    ContDiff ℝ ∞ (cosSecond k) := by
  have a := entire_slope (fun x => (Complex.hasDerivAt_cos x).differentiableAt) k
  have b := entire_slope a k
  have re (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
      ContDiff ℝ ∞ (fun h : ℝ => (f h).re) :=
    Complex.reCLM.contDiff.comp ((hf.contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)
  exact ⟨re _ a,re _ b⟩

private theorem cos_steps (k h : ℝ) :
    (h-k)*cosSlope k h=Real.cos h-Real.cos k ∧
    (h-k)*cosSecond k h=cosSlope k h+Real.sin k := by
  have a (f : ℂ → ℂ) := congrArg Complex.re (sub_smul_dslope f (k:ℂ) h)
  have b := a Complex.cos
  have c := a (dslope Complex.cos k)
  rw [dslope_same,(Complex.hasDerivAt_cos _).deriv] at c
  simp [smul_eq_mul,←Complex.ofReal_cos,←Complex.ofReal_sin] at b c
  exact ⟨b,c⟩

def flightSpeed (d : ℝ) (s : Bool) (k : ℝ) :=
  waveSign s*(Real.sin k/bandFrequency d k)

private def bandSlope (d k h : ℝ) :=
  -2*cosSlope k h/(bandFrequency d h+bandFrequency d k)

def bandRemainder (d k h : ℝ) :=
  (-2*cosSecond k h-(Real.sin k/bandFrequency d k)*bandSlope d k h)/
    (bandFrequency d h+bandFrequency d k)

theorem flight_taylor {d : ℝ} (hd : 0<d) (k h : ℝ) :
    bandFrequency d h=bandFrequency d k+(Real.sin k/bandFrequency d k)*(h-k)+
      (h-k)^2*bandRemainder d k h := by
  obtain ⟨a,b⟩ := cos_steps k h
  have p := band_frequency_pos hd k
  have e := (add_pos (band_frequency_pos hd h) p).ne'
  have f : (h-k)*bandSlope d k h=bandFrequency d h-bandFrequency d k := by
    rw [bandSlope,←mul_div_assoc,div_eq_iff e]
    linear_combination -2*a - band_frequency_sq hd h + band_frequency_sq hd k
  have g : (h-k)*bandRemainder d k h=bandSlope d k h-Real.sin k/bandFrequency d k := by
    rw [bandRemainder,←mul_div_assoc,div_eq_iff e]
    have v := div_mul_cancel₀ (-2*cosSlope k h) e
    change bandSlope d k h*_= _ at v
    linear_combination -2*b - (Real.sin k/bandFrequency d k)*f - v +
      2*(div_mul_cancel₀ (Real.sin k) p.ne')
  linear_combination -f - (h-k)*g

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {d h : E → ℝ}

theorem band_smooth_at (a : ContDiffAt ℝ ∞ d x) (b : ContDiffAt ℝ ∞ h x)
    (p : 0<d x) : ContDiffAt ℝ ∞ (fun y => bandFrequency (d y) (h y)) x := by
  unfold bandFrequency
  apply ContDiffAt.sqrt
  · fun_prop
  · linarith [Real.cos_le_one (h x)]

theorem remainder_smooth_at (a : ContDiffAt ℝ ∞ d x) (b : ContDiffAt ℝ ∞ h x)
    (p : 0<d x) (k : ℝ) :
    ContDiffAt ℝ ∞ (fun y => bandRemainder (d y) k (h y)) x := by
  have f := band_smooth_at a b p
  have g := band_smooth_at a (contDiffAt_const (c:=k)) p
  have z := (add_pos (band_frequency_pos p (h x)) (band_frequency_pos p k)).ne'
  have u := (cos_slope_smooth k).1.contDiffAt.comp x b
  have v := (cos_slope_smooth k).2.contDiffAt.comp x b
  exact ((contDiffAt_const.mul v).sub
    ((contDiffAt_const.div g (band_frequency_pos p k).ne').mul
    ((contDiffAt_const.mul u).div (f.add g) z))).div (f.add g) z

end
end SlabHeat3D
