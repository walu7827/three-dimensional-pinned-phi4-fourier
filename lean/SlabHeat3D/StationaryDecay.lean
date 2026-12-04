import SlabHeat3D.RidgeSlices
import SlabHeat3D.SquareBoxBound
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Set

theorem ridge_decay {b : Control} {z e d k : RealTriple} {g : LinePoint → Direction}
    {n : ℕ} {δ M K i j : ℝ} (a : RidgeEstimate b z e d k g n δ M K)
    (hi : i^2=1) (hj : j^2=1) {w : AngularPoint → ℂ}
    (h : RidgeBox b δ (ridgePhase z e d k g) w) (sm : ContDiff ℝ 3 w) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : Control) (t : ℝ), 0<t →
      ‖∫ r, localWave (squarePhase (ridgePhase z e d k g) i j) u t w r‖≤C*t^(-((7:ℝ)/6)) := by
  have d : ContDiff ℝ 2 (axisD ey w) := axis_smooth sm (by norm_num) _
  have s : ContDiff ℝ 1 (axisD ex (axisD ey w)) := axis_smooth d (by norm_num) _
  have box := (h.axis ey).axis ex
  obtain ⟨A,p,line⟩ := ridge_slices a box s
  refine ⟨576*A,by positivity,?_⟩
  intro u t ht
  rw [ridge_parts h sm]
  apply (square_box_bound box s.continuous hi hj ht (line u t ht)).trans
  have eq : t^(-((7:ℝ)/6))=t^(-((1:ℝ)/2))*(t^(-((1:ℝ)/2))*t^(-((1:ℝ)/6))) := by
    rw [←Real.rpow_add ht,←Real.rpow_add ht]
    norm_num
  rw [eq]
  exact le_of_eq (by ring)

/-- Rank two or three. The chart covers arbitrary coupled C³ amplitudes
in one fixed neighborhood of the original mass, velocity and angles. -/
theorem regular_plane_decay {m : ℝ} (hm : 0<m) {v z : RealTriple}
    (hv : Stationary m v z) (rank : ¬SmallRank m z) :
    ∃ η : ℝ, 0<η ∧ ∀ a : AngularPoint → ℂ, ContDiff ℝ 3 a →
      tsupport a ⊆ Metric.ball ((m,v),z) η →
      ∃ C : ℝ, 0<C ∧ ∀ (u : Control) (t : ℝ), 0<t →
        Integrable (angleWave u t a) ∧ ‖∫ y, angleWave u t a y‖≤C*t^(-((7:ℝ)/6)) := by
  obtain ⟨e,d,k,g,n,δ,M,K,h⟩ := ridge_estimate hm hv rank
  obtain ⟨i,j,hi,hj,T,U,pair,split⟩ := ridge_chart hm hv h.frame h.graph
  obtain ⟨η,χ,p,win⟩ := pair.window (ridge_room h.positive.1 (h.graph.phase_smooth hm)) split
  refine ⟨η,p,?_⟩
  intro a ha sub
  obtain ⟨cp,room,sm⟩ := win.weight ha
  obtain ⟨C,hc,bound⟩ := ridge_decay h hi hj ⟨cp,room⟩ sm
  refine ⟨C,hc,?_⟩
  intro u t ht
  rw [win.integral sub]
  exact ⟨angle_wave_integrable (ha.of_le (by norm_num)) sub u t,bound u t ht⟩

/-- All stationary centers, including those on periodic faces. This is a
full-space integral in a lifted angular neighborhood. -/
theorem stationary_angle_decay {m : ℝ} (hm : 0<m) {v z : RealTriple}
    (hv : Stationary m v z) :
    ∃ η : ℝ, 0<η ∧ ∀ a : AngularPoint → ℂ, ContDiff ℝ 3 a →
      tsupport a ⊆ Metric.ball ((m,v),z) η →
      ∃ C : ℝ, 0<C ∧ ∀ (u : Control) (t : ℝ), 0<t →
        Integrable (angleWave u t a) ∧ ‖∫ y, angleWave u t a y‖≤C*t^(-((7:ℝ)/6)) := by
  by_cases rank : SmallRank m z
  · obtain ⟨η,p,h⟩ := rank_one_angle_decay hm hv rank
    exact ⟨η,p,fun a ha => h a (ha.of_le (by norm_num))⟩
  exact regular_plane_decay hm hv rank
end Dispersion

end
end SlabHeat3D
