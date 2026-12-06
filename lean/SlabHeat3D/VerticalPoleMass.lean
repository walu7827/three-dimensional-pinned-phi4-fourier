import SlabHeat3D.CausalFourierLaplace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace SlabHeat3D
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem vertical_pole_difference {η : ℝ} (hp : 0<η) (y : ℝ) :
    1/verticalPoint η y-1/verticalPoint (-η) y=
      ((2*η:ℝ):ℂ)*(((η^2+y^2)⁻¹:ℝ):ℂ) := by
  have a : verticalPoint η y≠0 := fun e => hp.ne' (congrArg Complex.re e)
  have b : verticalPoint (-η) y≠0 := fun e => (neg_ne_zero.mpr hp.ne') (congrArg Complex.re e)
  have d : ((η^2+y^2:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.ofReal_inv]
  field_simp
  simp only [vertical_point_parts,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_ofNat]
  ring_nf
  simp [Complex.I_sq]

/-- The two pole integrals are combined on the same finite height interval.
There is no assertion of absolute integrability for either unpaired pole. -/
theorem vertical_pole_mass {η : ℝ} (hp : 0<η) :
    Tendsto (fun T : ℝ => ∫ y in -T..T, (1/verticalPoint η y-1/verticalPoint (-η) y))
      atTop (𝓝 ((2*Real.pi:ℝ):ℂ)) := by
  have p : Tendsto (fun T : ℝ => T/η) atTop atTop := tendsto_id.atTop_div_const hp
  have n : Tendsto (fun T : ℝ => -T/η) atTop atBot := by
    simpa [Function.comp_def,neg_div] using tendsto_neg_atTop_atBot.comp p
  have a := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have b := Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  have h := (((a.comp p).sub (b.comp n)).const_mul η⁻¹).const_mul (2*η)
  rw [show 2*η*(η⁻¹*(Real.pi/2- -(Real.pi/2)))=2*Real.pi by field_simp; ring] at h
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp h).congr'
  apply Eventually.of_forall; intro T
  simp_rw [vertical_pole_difference hp]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,integral_inv_sq_add_sq hp.ne']
  simp

end
end SlabHeat3D
