import SlabHeat3D.OrderedPair
import SlabHeat3D.ClockDomain
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ

theorem track_measurable (u : ℝ) : MeasurableSet (trackDomain u) := by
  unfold trackDomain
  simp only [setOf_and]
  measurability

theorem order_measurable (T : ℝ) : MeasurableSet (orderDomain T) := by
  unfold orderDomain trackDomain
  simp only [Set.mem_Ioo,setOf_and]
  measurability

theorem track_integrable {E : Type} [NormedAddCommGroup E] {f : FourTimes → E}
    (c : Continuous f) (u : ℝ) : IntegrableOn f (trackDomain u) := by
  have k := isCompact_Icc (a := (0:ℝ)) (b := u)
  apply (c.continuousOn.integrableOn_compact (k.prod (k.prod (k.prod k)))).mono_set
  rintro ⟨r,t,s,v⟩ ⟨a,b,d,e,g,h⟩
  exact ⟨⟨a.le,(b.trans d).le⟩,⟨(a.trans b).le,d.le⟩,⟨e.le,(g.trans h).le⟩,(e.trans g).le,h.le⟩

theorem order_integrable {f : FiveTimes → ℂ} (c : Continuous f) (T : ℝ) :
    Integrable ((orderDomain T).indicator f) volume := by
  rw [integrable_indicator_iff (order_measurable T)]
  have k := isCompact_Icc (a := (0:ℝ)) (b := T)
  apply (c.continuousOn.integrableOn_compact (k.prod (k.prod (k.prod (k.prod k))))).mono_set
  rintro ⟨u,r,t,s,v⟩ ⟨⟨p,q⟩,a,b,d,e,g,h⟩
  exact ⟨⟨p.le,q.le⟩,⟨a.le,(b.trans (d.trans q)).le⟩,⟨(a.trans b).le,(d.trans q).le⟩,
    ⟨e.le,(g.trans (h.trans q)).le⟩,(e.trans g).le,(h.trans q).le⟩

theorem lag_continuous (V : VType) (i j : I) : Continuous (fun t => lagCov V t i j) := by
  have h (k l : I) : Continuous (fun t => positionReading V V⁻¹ t k l) := by
    have c : Continuous (fun t => oneCoefficientFlow V t (energyPositionRow V⁻¹ l)) :=
      continuous_iff_continuousAt.mpr (fun t => (one_coefficient_flow_derivative V _ t).continuousAt)
    unfold positionReading dotProduct
    fun_prop
  simp only [lagCov,←not_le,ite_not]
  apply (h j i).if_le ((h i j).comp continuous_id.neg) continuous_const continuous_id
  intro t ht
  change 0=t at ht
  subst t
  simp only [Function.comp_apply,id_eq,neg_zero,positionReading,
    oneCoefficientFlow,zero_smul,NormedSpace.exp_zero,ContinuousLinearMap.one_apply]
  exact dotProduct_comm _ _

theorem ordered_continuous (V : VType) (w : PairIndex n M) :
    Continuous (fun z : FiveTimes => orderedTerm V w z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  obtain ⟨i,k,j,l,p,o⟩ := w
  have q (i j : I) {f : FiveTimes → ℝ} (h : Continuous f) :
      Continuous fun z => qpLeg V (f z) i j := (qp_continuous V i j).comp h
  have v (i j : I) {f : FiveTimes → ℝ} (h : Continuous f) :
      Continuous fun z => ppLeg V (f z) i j := (pp_continuous V i j).comp h
  have b (i j : I) {f : FiveTimes → ℝ} (h : Continuous f) :
      Continuous fun z => lagCov V (f z) i j := (lag_continuous V i j).comp h
  simp only [orderedTerm,orderedChain]
  fun_prop (disch := aesop)


end
end SlabHeat3D
