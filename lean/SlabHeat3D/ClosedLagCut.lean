import SlabHeat3D.AbsoluteTriangle
import SlabHeat3D.RestrictedGraph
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

def lagSquare (L : ℝ) := lagCut (Icc (-L) L ×ˢ Icc (-L) L)

theorem lag_square_measurable (L : ℝ) : MeasurableSet (lagSquare L) :=
  lag_cut_measurable (measurableSet_Icc.prod measurableSet_Icc)

theorem lag_endpoints (L : ℝ) :
    ∀ᵐ p : FiveTimes, (p.1 ∈ Icc (-L) L → p.1 ∈ Ioo (-L) L) ∧
      (p.2.1 ∈ Icc (-L) L → p.2.1 ∈ Ioo (-L) L) := by
  have a : Ioo (-L) L =ᵐ[(volume : Measure ℝ)] Icc (-L) L := Ioo_ae_eq_Icc
  have x := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure FourTimes))).ae_eq_comp a
  have y := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae_eq_comp
    ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (ℝ × ℝ × ℝ)))).ae_eq_comp a)
  filter_upwards [x,y] with p i j
  exact ⟨(Iff.of_eq i).mpr,(Iff.of_eq j).mpr⟩

theorem cut_norm_control (V : VType) {T L : ℝ} (ht : 0<T)
    {S : Set FiveTimes} (m : MeasurableSet S) (cut : T≤L ∨ S ⊆ lagSquare L) :
    (∫ p in S, ‖orderDensity V T p‖)≤∫ p, ‖lagDensity V T L p‖ := by
  let f := S.indicator (fun p => ‖orderDensity V T p‖)
  have i : Integrable f volume := (order_density_integrable V T).norm.indicator m
  have a : AEStronglyMeasurable f (Measure.map fromLag volume) := by
    rw [clock_preserving.map_eq]
    exact i.aestronglyMeasurable
  have e := integral_map clock_preserving.measurable.aemeasurable a
  rw [clock_preserving.map_eq] at e
  rw [←integral_indicator m,e]
  apply integral_mono_ae (clock_preserving.integrable_comp_of_integrable i)
    (clipped_integrable V ht L).norm
  filter_upwards [lag_endpoints L] with p ends
  change f (fromLag p)≤‖lagDensity V T L p‖
  by_cases s : fromLag p ∈ S
  · unfold f
    rw [indicator_of_mem s]
    by_cases o : fromLag p ∈ orderDomain T
    · have box : p ∈ lagBox L := by
        obtain ⟨x,y,d,e',h⟩ := p
        obtain ⟨j,t⟩ := (clock_domain T x y d e' h).mp o
        have q : x ∈ Ioo (-L) L ∧ y ∈ Ioo x L ∧ d ∈ Ioo x y := by
          rcases cut with k|k
          · exact clock_inside k j t
          · have v := (lag_cut_exact (Icc (-L) L ×ˢ Icc (-L) L) x y d e' h).mp (k s)
            exact ⟨ends.1 v.1,⟨j.1.trans j.2.1,(ends.2 v.2).2⟩,j.1,j.2.1⟩
        exact ⟨q.1,q.2.1,q.2.2,j.2.2.1,j.2.2.2⟩
      rw [clipped_density V ht,indicator_of_mem box]
      exact le_rfl
    · rw [orderDensity,indicator_of_notMem o,norm_zero]
      exact norm_nonneg _
  · unfold f
    rw [indicator_of_notMem s]
    exact norm_nonneg _


end
end SlabHeat3D
