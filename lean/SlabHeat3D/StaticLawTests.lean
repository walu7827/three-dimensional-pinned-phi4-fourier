import SlabHeat3D.GradientNoise
namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M

private theorem temperate_cos : Function.HasTemperateGrowth Real.cos := by
  refine ⟨by fun_prop,fun k => ⟨0,1,fun x => ?_⟩⟩
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,pow_zero,mul_one]
    using Real.abs_iteratedDeriv_cos_le_one k x

private theorem temperate_sin : Function.HasTemperateGrowth Real.sin := by
  refine ⟨by fun_prop,fun k => ⟨0,1,fun x => ?_⟩⟩
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,pow_zero,mul_one]
    using Real.abs_iteratedDeriv_sin_le_one k x

/-- The tests in R7 determine the full finite-dimensional marginal. -/
theorem static_law_of_tests {μ σ : Measure Ph} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    (e : ∀ f : Ph → ℝ,Function.HasTemperateGrowth f → (∫ x,f x ∂μ)=∫ x,f x ∂σ) : μ=σ := by
  apply Measure.ext_of_charFunDual
  funext L
  have a (m : Measure Ph) [IsFiniteMeasure m] :
      Integrable (fun x => Complex.exp ((L x : ℂ)*Complex.I)) m := by
    apply (integrable_const (μ:=m) (1:ℝ)).mono' (by fun_prop)
    exact ae_of_all _ (fun x => by simp [Complex.norm_exp])
  rw [charFunDual_apply,charFunDual_apply]
  apply Complex.ext
  · refine (integral_re (a μ)).symm.trans (Eq.trans ?_ (integral_re (a σ)))
    change (∫ x,(Complex.exp ((L x : ℂ)*Complex.I)).re ∂μ)=
      ∫ x,(Complex.exp ((L x : ℂ)*Complex.I)).re ∂σ
    simp_rw [Complex.exp_ofReal_mul_I_re]
    exact e _ (temperate_cos.comp L.hasTemperateGrowth)
  · refine (integral_im (a μ)).symm.trans (Eq.trans ?_ (integral_im (a σ)))
    change (∫ x,(Complex.exp ((L x : ℂ)*Complex.I)).im ∂μ)=
      ∫ x,(Complex.exp ((L x : ℂ)*Complex.I)).im ∂σ
    simp_rw [Complex.exp_ofReal_mul_I_im]
    exact e _ (temperate_sin.comp L.hasTemperateGrowth)

end
end SlabHeat3D
