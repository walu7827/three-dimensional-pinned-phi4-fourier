import SlabHeat3D.NewLegCovariance
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [Fintype X] {μ : Measure ℝ}

def asEuclidean : (X → ℂ) →L[ℝ] EuclideanSpace ℂ X :=
  LinearMap.toContinuousLinearMap {
    toFun := WithLp.toLp 2
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl
  }

theorem as_euclidean_norm (x : X → ℂ) : ‖asEuclidean x‖=cLength x :=
  EuclideanSpace.norm_eq _

theorem length_integral_le {f : ℝ → X → ℂ} (hf : ∀ x,Integrable (fun t => f t x) μ)
    {b : ℝ → ℝ} (hb : Integrable b μ) (h : ∀ᵐ t ∂μ,cLength (f t)≤b t) :
    cLength (fun x => ∫ t,f t x ∂μ)≤∫ t,b t ∂μ := by
  have i : Integrable f μ := integrable_pi_iff.mpr hf
  have g := asEuclidean.integrable_comp i
  rw [show (fun x => ∫ t,f t x ∂μ)=∫ t,f t ∂μ from (funext (eval_integral hf)).symm,
    ←as_euclidean_norm,←asEuclidean.integral_comp_comm i]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae g.norm hb
  simpa only [Function.comp_apply,as_euclidean_norm] using h

theorem length_mul (w : ℂ) (v : X → ℂ) :
    cLength (fun x => w*v x)=‖w‖*cLength v := by
  unfold cLength cMass
  simp only [norm_mul,mul_pow,←mul_sum,Real.sqrt_mul (sq_nonneg ‖w‖),Real.sqrt_sq (norm_nonneg w)]

end
end SlabHeat3D
