import SlabHeat3D.PhysicalSourceDuhamel
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff Matrix SchwartzMap

/-- Angular frequency with the paper's positive sign. -/
theorem source_phase_sum (ξ a b : ℝ) :
    portPhase ξ (a+b)=portPhase ξ a*portPhase ξ b := by
  simp only [portPhase,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

/-- Fourier inversion on the sum of the clocks. This uses L¹ on the
actual product of time domains, which may include the whole half-line. -/
theorem source_fourier_measure {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {b w : ℝ → ℂ} (ib : Integrable b) (r : ℝ)
    (inv : ∀ t,0≤t → (∫ η,b η*portPhase (η/r) t)=w t)
    {d : E → ℝ} (md : Measurable d) (pos : ∀ᵐ x ∂μ,0≤d x)
    {f : E → ℂ} (i : Integrable f μ) :
    Integrable (fun x => w (d x)*f x) μ ∧
    Integrable (fun η => b η*∫ x,portPhase (η/r) (d x)*f x ∂μ) ∧
    (∫ x,w (d x)*f x ∂μ)=∫ η,b η*∫ x,portPhase (η/r) (d x)*f x ∂μ := by
  let g := fun η x => b η*(portPhase (η/r) (d x)*f x)
  have m : Measurable (fun z : ℝ × E => portPhase (z.1/r) (d z.2)) := by
    unfold portPhase
    fun_prop
  have j : Integrable (Function.uncurry g) (volume.prod μ) := by
    refine ((ib.mul_prod i).bdd_mul m.aestronglyMeasurable
      (Eventually.of_forall fun z => (port_phase_unit _ _).le)).congr ?_
    filter_upwards with z
    simp only [Function.uncurry,g]
    ring
  have e : (fun x => ∫ η,g η x)=ᵐ[μ] fun x => w (d x)*f x := by
    filter_upwards [pos] with x hx
    simp only [g,←mul_assoc]
    rw [integral_mul_const,inv _ hx]
  have a (η) : (∫ x,g η x ∂μ)=b η*∫ x,portPhase (η/r) (d x)*f x ∂μ :=
    integral_const_mul _ _
  refine ⟨j.integral_prod_right.congr e,j.integral_prod_left.congr (Eventually.of_forall a),?_⟩
  rw [←integral_congr_ae e,←integral_integral_swap (f:=g) j]
  exact integral_congr_ae (Eventually.of_forall a)

end
end SlabHeat3D
