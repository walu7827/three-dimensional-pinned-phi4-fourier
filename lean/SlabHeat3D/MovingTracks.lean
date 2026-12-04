import SlabHeat3D.OrderedDecay
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set Filter

theorem track_endpoints (u : ℝ) : ∀ᵐ p : FourTimes, p.2.1≠u ∧ p.2.2.2≠u := by
  have a := (volume : Measure ℝ).ae_ne u
  have b := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (ℝ × ℝ)))).ae a
  have c := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae a)
  exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae (b.and c)

theorem track_local {x u : ℝ} (h : x≠u) : ∀ᶠ t in 𝓝 u, x<t ↔ x<u := by
  rcases lt_or_gt_of_ne h with k|k
  · exact (eventually_gt_nhds k).mono fun _ p => iff_of_true p k
  · exact (eventually_lt_nhds k).mono fun _ p => iff_of_false (not_lt.mpr p.le) (not_lt.mpr k.le)

theorem track_continuous {f : FiveTimes → ℝ} (c : Continuous f) :
    Continuous (fun t => ∫ p in trackDomain t, f (t,p)) := by
  simp_rw [←integral_indicator (track_measurable _)]
  apply continuous_iff_continuousAt.mpr
  intro u
  have k := isCompact_Icc (a := (0:ℝ)) (b := u+1)
  obtain ⟨C,b⟩ := (k.prod (k.prod (k.prod (k.prod k)))).exists_bound_of_continuousOn c.continuousOn
  have i : Integrable ((trackDomain (u+1)).indicator (fun _ => |C|)) volume :=
    (integrable_indicator_iff (track_measurable _)).mpr (track_integrable continuous_const _)
  refine continuousAt_of_dominated ?_ ?_ i ?_
  · exact Eventually.of_forall fun t =>
      (((c.comp (continuous_const.prodMk continuous_id)).measurable).indicator
        (track_measurable t)).aestronglyMeasurable
  · filter_upwards [eventually_lt_nhds (lt_add_one u)] with t ht
    apply ae_of_all
    intro p
    by_cases h : p ∈ trackDomain t
    · obtain ⟨a,d,e,g,j,l⟩ := h
      have m := e.trans ht
      have n := l.trans ht
      have w : p ∈ trackDomain (u+1) := ⟨a,d,m,g,j,n⟩
      rw [indicator_of_mem (show p ∈ trackDomain t from ⟨a,d,e,g,j,l⟩),indicator_of_mem w]
      exact (b (t,p) ⟨⟨(a.trans (d.trans e)).le,ht.le⟩,⟨a.le,(d.trans m).le⟩,
        ⟨(a.trans d).le,m.le⟩,⟨g.le,(j.trans n).le⟩,(g.trans j).le,n.le⟩).trans (le_abs_self _)
    · rw [indicator_of_notMem h,norm_zero]
      exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  · filter_upwards [track_endpoints u] with p hp
    have m : ∀ᶠ t in 𝓝 u, p ∈ trackDomain t ↔ p ∈ trackDomain u := by
      filter_upwards [track_local hp.1,track_local hp.2] with t a b'
      simp only [trackDomain,mem_setOf_eq,a,b']
    by_cases h : p ∈ trackDomain u
    · apply (c.comp (continuous_id.prodMk (continuous_const (y := p)))).continuousAt.congr_of_eventuallyEq
      exact m.mono fun t ht => indicator_of_mem (ht.mpr h) _
    · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
      exact m.mono fun t ht => indicator_of_notMem (mt ht.mp h) _


end
end SlabHeat3D
