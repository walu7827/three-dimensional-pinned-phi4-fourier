import SlabHeat3D.GradientHeatLimit

namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

local notation "J" => Set.Ioo (-1:ℝ) 1
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A common majorant on the amplitude interval. Products are used
both before and after moving one derivative to the Gibbs weight. -/
def HeatBound (μ : Measure X) (F : ℝ → X → ℝ) : Prop :=
  (∀ r,Measurable (F r)) ∧ ∃ B,MomentBound μ B ∧ ∀ r ∈ J,∀ x,|F r x|≤B x

variable {F G : ℝ → X → ℝ}
theorem heat_bound_mul (f : HeatBound μ F) (g : HeatBound μ G) :
    HeatBound μ (fun r x => F r x*G r x) := by
  obtain ⟨mf,_,a,u⟩ := f
  obtain ⟨mg,_,d,w⟩ := g
  refine ⟨fun r => (mf r).mul (mg r),_,moment_mul a d,fun r hr x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (u r hr x) (w r hr x) (abs_nonneg _) (a.pos _)

theorem heat_bound_sub (f : HeatBound μ F) (g : HeatBound μ G) :
    HeatBound μ (fun r x => F r x-G r x) := by
  obtain ⟨mf,_,a,u⟩ := f
  obtain ⟨mg,_,d,w⟩ := g
  exact ⟨fun r => (mf r).sub (mg r),_,moment_add a d,fun r hr x =>
    (abs_sub _ _).trans (add_le_add (u r hr x) (w r hr x))⟩

theorem heat_bound_integrable (f : HeatBound μ F) {r : ℝ} (hr : r ∈ J) :
    Integrable (F r) μ := by
  obtain ⟨m,_,a,u⟩ := f
  exact (moment_integrable a).mono' (m r).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact u r hr x)

theorem heat_integral_derivative (f : HeatBound μ F) (g : HeatBound μ G)
    (d : ∀ x r,HasDerivAt (fun s => F s x) (G r x) r) {r : ℝ} (hr : r ∈ J) :
    HasDerivAt (fun s => ∫ x,F s x ∂μ) (∫ x,G r x ∂μ) r := by
  obtain ⟨m,_,a,u⟩ := g
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G)
    (Ioo_mem_nhds hr.1 hr.2) (Eventually.of_forall fun s => (f.1 s).aestronglyMeasurable)
    (heat_bound_integrable f hr) (m r).aestronglyMeasurable
    (ae_of_all _ fun x s hs => by rw [Real.norm_eq_abs]; exact u s hs x)
    (moment_integrable a) (ae_of_all _ fun x s _ => d x s)).2

variable {B U : Type*} [MeasurableSpace B] [MeasurableSpace U]
    {σ : Measure B} {τ : Measure U} [SFinite μ] [SFinite σ] [SFinite τ]

/-- Keep initial state and future noise together when averaging the
middle (Gaussian) coordinate. -/
theorem heat_reorder :
    MeasurePreserving (fun z : (X × U) × B => ((z.1.1,z.2),z.1.2))
      ((μ.prod τ).prod σ) ((μ.prod σ).prod τ) :=
  ((measurePreserving_prodAssoc μ σ τ).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc μ τ σ))

theorem heat_integrate_middle {f : (X × B) × U → ℝ} {g : X × U → ℝ}
    (i : Integrable f ((μ.prod σ).prod τ))
    (e : ∀ x w,(∫ y,f ((x,y),w) ∂σ)=g (x,w)) :
    Integrable g (μ.prod τ) ∧ (∫ z,f z ∂((μ.prod σ).prod τ))=∫ z,g z ∂(μ.prod τ) := by
  have p := heat_reorder (μ:=μ) (σ:=σ) (τ:=τ)
  have j := p.integrable_comp_of_integrable i
  have eq : (fun z : X × U => ∫ y,f ((z.1,y),z.2) ∂σ)=g := funext fun z => e z.1 z.2
  rw [←eq,←p.hasLaw.integral_comp i.aestronglyMeasurable,integral_prod _ j]
  exact ⟨j.integral_prod_left,rfl⟩

end
end SlabHeat3D
