import SlabHeat3D.CollisionMorseSplitting
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Function.JacobianOneDim
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


open ProbabilityTheory

theorem poissonWidth_continuous {η : ℝ} (h : 0<η) : Continuous (poissonWidth η) := by
  exact continuous_const.div (continuous_const.mul (continuous_const.add (continuous_id.pow 2)))
    (fun x => mul_ne_zero Real.pi_ne_zero (by change η^2+x^2≠0; positivity))

private theorem width_mass {η : ℝ} (h : 0<η) :
    (∫⁻ a : ℝ,ENNReal.ofReal (poissonWidth η a))=1 := by
  let γ : ℝ≥0 := ⟨η,h.le⟩
  have e : γ≠0 := ne_of_gt (show 0<γ from h)
  rw [←lintegral_cauchyPDF_eq_one 0 e]
  apply lintegral_congr
  intro x
  unfold cauchyPDF cauchyPDFReal poissonWidth
  congr 1
  change η/(π*(η^2+x^2))=π⁻¹*η*((x-0)^2+η^2)⁻¹
  rw [sub_zero,add_comm (x^2),div_eq_mul_inv,mul_inv]
  ring

private theorem radial_width {η s : ℝ} (h : 0<η) (hs : s^2=1) (b : ℝ) :
    (∫⁻ t in Set.Ioi (0:ℝ),ENNReal.ofReal t*ENNReal.ofReal (poissonWidth η (s*t^2+b)))≤1 := by
  let f := fun t : ℝ => s*t^2+b
  have d : ∀ t ∈ Set.Ioi (0:ℝ),HasDerivWithinAt f (s*(2*t)) (Set.Ioi 0) t := by
    intro t _
    simpa [f] using ((((hasDerivAt_id' t).pow 2).const_mul s).add_const b).hasDerivWithinAt
      (s := Set.Ioi (0:ℝ))
  have inj : Set.InjOn f (Set.Ioi 0) := by
    intro x hx y hy e
    have sn : s≠0 := by intro z; simp [z] at hs
    have a : x^2=y^2 := mul_left_cancel₀ sn (add_right_cancel e)
    exact (sq_eq_sq₀ (le_of_lt hx) (le_of_lt hy)).mp a
  have m := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi d inj
    (fun x => ENNReal.ofReal (poissonWidth η x))
  rw [←width_mass h]
  rw [←setLIntegral_univ (f := fun a => ENNReal.ofReal (poissonWidth η a))]
  refine le_trans ?_ (lintegral_mono_set (Set.subset_univ (f '' Set.Ioi 0)))
  rw [m]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0<t at ht
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rcases sq_eq_one_iff.mp hs with e|e <;> rw [e] <;> simp [abs_of_pos ht] <;> linarith

/-- R6 before (54). With the third square and all parameters absorbed in
the arbitrary shift, the same-sign plane has bounded mass at every width. -/
theorem collision_plane_width {η s : ℝ} (h : 0<η) (hs : s^2=1) (b : ℝ) :
    (∫⁻ v : ℝ × ℝ,ENNReal.ofReal (poissonWidth η (s*(v.1^2+v.2^2)+b)))≤
      ENNReal.ofReal (π- -π) := by
  rw [←lintegral_comp_polarCoord_symm,polarCoord_target,Measure.volume_eq_prod,
    ←Measure.prod_restrict]
  have e (v : ℝ × ℝ) :
      (polarCoord.symm v).1^2+(polarCoord.symm v).2^2=v.1^2 := by
    rw [polarCoord_symm_apply]
    dsimp
    linear_combination v.1^2 * Real.sin_sq_add_cos_sq v.2
  simp_rw [e,smul_eq_mul]
  rw [lintegral_prod_symm _ (by
    apply Measurable.aemeasurable
    exact measurable_fst.ennreal_ofReal.mul
      (((poissonWidth_continuous h).measurable.comp (by fun_prop)).ennreal_ofReal))]
  exact (lintegral_mono (fun _ => radial_width h hs b)).trans (by simp [Real.volume_Ioo])

end
end SlabHeat3D
