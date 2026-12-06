import SlabHeat3D.HeatDomination

namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

variable {X B U : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace U]
    {μ : Measure X} {σ : Measure B} {τ : Measure U} [SFinite μ] [SFinite σ] [SFinite τ]
local notation "Q" => Measure.prod (Measure.prod μ σ) τ

/-- Apply integration by parts on initial-state sections. Fubini
supplies exactly the three integrability premises on almost every
section, with the Gaussian vector and the future noise fixed. -/
theorem heat_section_parts {A B₁ C : (X × B) × U → ℝ}
    (a : Integrable A Q) (d : Integrable B₁ Q) (e : Integrable C Q)
    (parts : ∀ y w,Integrable (fun x => A ((x,y),w)) μ →
      Integrable (fun x => B₁ ((x,y),w)) μ → Integrable (fun x => C ((x,y),w)) μ →
      (∫ x,B₁ ((x,y),w) ∂μ)=-(∫ x,C ((x,y),w) ∂μ)) :
    (∫ z,B₁ z ∂Q)=-(∫ z,C z ∂Q) := by
  rw [integral_prod_symm _ d,integral_prod_symm _ e,←integral_neg]
  apply integral_congr_ae
  filter_upwards [a.prod_left_ae,d.prod_left_ae,e.prod_left_ae] with w aw dw ew
  rw [integral_prod_symm _ dw,integral_prod_symm _ ew,←integral_neg]
  apply integral_congr_ae
  filter_upwards [aw.prod_left_ae,dw.prod_left_ae,ew.prod_left_ae] with y ay dy ey
  exact parts y w ay dy ey

theorem heat_drop_middle [IsProbabilityMeasure σ] :
    MeasurePreserving (fun z : (X × B) × U => (z.1.1,z.2)) Q (μ.prod τ) :=
  (measurePreserving_fst (μ:=μ) (ν:=σ)).prod (MeasurePreserving.id τ)

end
end SlabHeat3D
