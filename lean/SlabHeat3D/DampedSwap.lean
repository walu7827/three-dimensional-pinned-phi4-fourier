import SlabHeat3D.DampedCosine
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
variable {α : Type} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} {A : α → ℂ} {φ : α → ℝ}

theorem cosine_norm (t : ℝ) : ‖(Real.cos t:ℂ)‖≤1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact Real.abs_cos_le_one t

theorem cosine_integrable (a : Integrable A μ) (c : Continuous φ) (u : ℝ) :
    Integrable (fun z => (Real.cos (u*φ z):ℂ)*A z) μ :=
  a.bdd_mul (Complex.continuous_ofReal.comp
    (Real.continuous_cos.comp (continuous_const.mul c))).aestronglyMeasurable
    (Eventually.of_forall fun _ => cosine_norm _)

theorem cosine_average_cont (a : Integrable A μ) (c : Continuous φ) :
    Continuous (fun u => ∫ z,(Real.cos (u*φ z):ℂ)*A z ∂μ) := by
  refine continuous_of_dominated (fun u => (cosine_integrable a c u).aestronglyMeasurable)
    ?_ a.norm ?_
  · intro u
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (cosine_norm _)
  · filter_upwards with z
    fun_prop

def dampedLine (η : ℝ) (φ : α → ℝ) (A : α → ℂ) (u : ℝ) (z : α) :=
  (Real.exp (-η*u):ℂ)*((Real.cos (u*φ z):ℂ)*A z)

theorem damped_line_integrable (a : Integrable A μ) (c : Continuous φ)
    {η : ℝ} (h : 0<η) :
    Integrable (Function.uncurry (dampedLine η φ A)) ((volume.restrict (Ioi (0:ℝ))).prod μ) := by
  have t : Integrable (fun u => (Real.exp (-η*u):ℂ)) (volume.restrict (Ioi (0:ℝ))) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) 0).ofReal
  have b : Continuous (fun z : ℝ × α => (Real.cos (z.1*φ z.2):ℂ)) := by fun_prop
  have e := (t.mul_prod a).bdd_mul b.aestronglyMeasurable
    (Eventually.of_forall fun z => cosine_norm (z.1*φ z.2))
  apply e.congr
  filter_upwards with z
  simp only [Function.uncurry,dampedLine]
  ring

variable [SFinite μ]

theorem damped_average_integrable (a : Integrable A μ) (c : Continuous φ)
    {η : ℝ} (h : 0<η) :
    Integrable (fun u => (Real.exp (-η*u):ℂ)*(∫ z,(Real.cos (u*φ z):ℂ)*A z ∂μ))
      (volume.restrict (Ioi (0:ℝ))) := by
  simp_rw [←integral_const_mul]
  exact (damped_line_integrable a c h).integral_prod_left

theorem damped_average_eq (a : Integrable A μ) (c : Continuous φ)
    {η : ℝ} (h : 0<η) :
    (∫ u in Ioi (0:ℝ),(Real.exp (-η*u):ℂ)*(∫ z,(Real.cos (u*φ z):ℂ)*A z ∂μ))=
    ∫ z,(resonanceKernel η (φ z):ℂ)*A z ∂μ := by
  simp_rw [←integral_const_mul]
  change (∫ u in Ioi (0:ℝ),∫ z,dampedLine η φ A u z ∂μ)=_
  rw [integral_integral_swap (damped_line_integrable a c h)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [dampedLine,←mul_assoc]
  rw [integral_mul_const,damped_cosine_integral h]

end
end SlabHeat3D
