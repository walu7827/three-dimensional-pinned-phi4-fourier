import SlabHeat3D.GibbsTemperate
import SlabHeat3D.BathKickLaw
import Mathlib.Analysis.Calculus.Taylor

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M]

private def ray (f : Phase n M → ℝ) (x v : Phase n M) (u : ℝ) := f (x+u • v)

private theorem ray_derivative {f : Phase n M → ℝ} (hf : ContDiff ℝ ∞ f)
    (x v : Phase n M) (u : ℝ) :
    deriv (ray f x v) u=fderiv ℝ f (x+u • v) v := by
  have h : HasDerivAt (fun t : ℝ => x+t • v) v u := by
    simpa using ((hasDerivAt_id u).smul_const v).const_add x
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u h).deriv

private theorem ray_second {f : Phase n M → ℝ} (hf : HasTemperateGrowth f)
    (x v : Phase n M) (u : ℝ) :
    iteratedDeriv 2 (ray f x v) u=
      fderiv ℝ (fun y => fderiv ℝ f y v) (x+u • v) v := by
  rw [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
  rw [show deriv (ray f x v) = ray (fun y => fderiv ℝ f y v) x v by funext t; exact ray_derivative hf.1 x v t]
  exact ray_derivative (phase_direction_temperate hf v).1 x v u

/-- On the fixed Gaussian space, subtracting the centered first-order
kick gives exactly half the true directional Hessian in the short-window limit. -/
theorem physical_frozen_kick_pointwise {f : Phase n M → ℝ} (hf : HasTemperateGrowth f)
    (x : Phase n M) (d : ℝ) (w : BathPort M → ℝ) :
    let v := scaledPortKick (n:=n) (portAmp d) w
    Tendsto (fun h : ℝ => (f (x+Real.sqrt h • v)-f x-Real.sqrt h*(fderiv ℝ f x v))/h)
      (𝓝[>] (0:ℝ)) (𝓝 (fderiv ℝ (fun y => fderiv ℝ f y v) x v/2)) := by
  let v := scaledPortKick (n:=n) (portAmp d) w
  let F := ray f x v
  have hF : ContDiff ℝ 2 F := (hf.1.of_le (show (2:WithTop ℕ∞)≤∞ by decide)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have ho := (taylor_isLittleO_univ (x₀:=0) hF).tendsto_div_nhds_zero
  have hs : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have ht (t : ℝ) : taylorWithinEval F 2 univ 0 t=F 0+t*(deriv F 0)+(t^2/2)*iteratedDeriv 2 F 0 := by
    rw [show (2:ℕ)=1+1 from rfl,taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval]
    simp only [iteratedDerivWithin_univ,sub_zero,smul_eq_mul]
    norm_num
    left; ring
  let H := iteratedDeriv 2 F 0
  have hzero : H=fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
    simpa [H,F] using ray_second hf x v 0
  have h1 : deriv F 0=fderiv ℝ f x v := by simpa [F] using ray_derivative hf.1 x v 0
  have e := (ho.comp hs).add_const (H/2)
  rw [zero_add,hzero] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  change (F (Real.sqrt h)-taylorWithinEval F 2 univ 0 (Real.sqrt h))/(Real.sqrt h-0)^2+_/2=_
  have hh' : 0<h := hh
  rw [ht,sub_zero,Real.sq_sqrt hh'.le,←hzero,h1]
  change (f (x+Real.sqrt h • v)-(f (x+(0:ℝ) • v)+Real.sqrt h*_+(h/2)*H))/h+H/2=_
  simp only [zero_smul,add_zero]; field_simp; ring

end
end SlabHeat3D
