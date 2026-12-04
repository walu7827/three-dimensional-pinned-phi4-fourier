import SlabHeat3D.TrackCompact
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

def insertionDomain (s : ℝ) : Set (ℝ × ℝ) :=
  {p | 0<p.1 ∧ p.1<p.2 ∧ p.2<s}

theorem insertion_measurable (s : ℝ) : MeasurableSet (insertionDomain s) := by
  unfold insertionDomain
  simp only [setOf_and]
  measurability

theorem insertion_integrable {f : ℝ × ℝ → ℝ} (c : Continuous f) (s : ℝ) :
    IntegrableOn f (insertionDomain s) := by
  have k := isCompact_Icc (a:=(0:ℝ)) (b:=s)
  apply (c.continuousOn.integrableOn_compact (k.prod k)).mono_set
  exact fun _ h => ⟨⟨h.1.le,(h.2.1.trans h.2.2).le⟩,(h.1.trans h.2.1).le,h.2.2.le⟩

theorem insertion_iterated {f : ℝ × ℝ → ℝ} (c : Continuous f) {s : ℝ} (hs : 0≤s) :
    (∫ p in insertionDomain s, f p)=
      ∫ t in (0:ℝ)..s, ∫ r in (0:ℝ)..t, f (r,t) := by
  have m := insertion_measurable s
  have i := (integrable_indicator_iff m).mpr (insertion_integrable c s)
  rw [←integral_indicator m,show (volume : Measure (ℝ × ℝ))=volume.prod volume from rfl,
    integral_prod_symm _ i,intervalIntegral.integral_of_le hs,
    integral_Ioc_eq_integral_Ioo,←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : t∈Ioo 0 s
  · rw [indicator_of_mem h,intervalIntegral.integral_of_le h.1.le,
      integral_Ioc_eq_integral_Ioo,←integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with r
    simp [indicator,insertionDomain,h.2,Set.mem_Ioo]
  rw [indicator_of_notMem h]
  have a (r : ℝ) : (r,t)∉insertionDomain s :=
    fun k => h ⟨k.1.trans k.2.1,k.2.2⟩
  simp only [indicator_of_notMem (a _),integral_zero]

theorem insertion_product (f g : ℝ × ℝ → ℝ) (s : ℝ) :
    (∫ p in trackDomain s, f (p.1,p.2.1)*g p.2.2)=
      (∫ p in insertionDomain s, f p)*(∫ p in insertionDomain s, g p) := by
  let e : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ FourTimes := MeasurableEquiv.prodAssoc
  have h : MeasurePreserving e := measurePreserving_prodAssoc volume volume volume
  have d : e ⁻¹' trackDomain s=insertionDomain s ×ˢ insertionDomain s := by
    ext p
    change (0<p.1.1 ∧ p.1.1<p.1.2 ∧ p.1.2<s ∧ 0<p.2.1 ∧ p.2.1<p.2.2 ∧ p.2.2<s) ↔
      (0<p.1.1 ∧ p.1.1<p.1.2 ∧ p.1.2<s) ∧ (0<p.2.1 ∧ p.2.1<p.2.2 ∧ p.2.2<s)
    tauto
  rw [←(h.restrict_preimage (track_measurable s)).integral_comp e.measurableEmbedding,d]
  exact setIntegral_prod_mul f g _ _


end
end SlabHeat3D
