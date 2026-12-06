import SlabHeat3D.GibbsTrace
import SlabHeat3D.WeightedDual
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ω" => PreparedSample n M
local notation "μ₀" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε
local notation "X" => microPath ν g ε 0
local notation "A" => equilibriumSourceAt (n:=n) (M:=M) ν g ε
local notation "R" => trueSource (n:=n) (M:=M) ν g ε
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n)
include hν hg he hn

theorem weighted_path_source {T : ℝ≥0} {s : Set ℝ} (sub : s ⊆ Ioc (0:ℝ) T)
    {w : ℝ → ℝ} (hw : MemLp w 2 (volume.restrict s)) :
    let H := fun z => ∫ t in s, w t*A t z
    MemLp H 2 μ₀ ∧ (∫ z, H z^2 ∂μ₀) ≤ area M*(∫ t in s, w t^2) := by
  letI := prepared_probability (n:=n) (M:=M) hν hg he
  obtain ⟨B,m,h⟩ := source_envelope (M:=M) hν hg he hn T
  exact weighted_dual (equilibriumSourceAt_measurable hν hg he) m (fun t ht => h t ht.2)
    (show 0≤area M by unfold area; positivity)
    (fun _ hf => ⟨source_trace_cont hν hg he hn hf,source_trace_square hν hg he hn hf T⟩) sub hw

/-- Round 12 (102) on the actual interacting Gibbs space. -/
theorem weighted_true_source {T : ℝ≥0} {s : Set ℝ} (sub : s ⊆ Ioc (0:ℝ) T)
    {w : ℝ → ℝ} (hw : MemLp w 2 (volume.restrict s)) :
    let H := fun x => ∫ t in s, w t*R t x
    MemLp H 2 G ∧ (∫ x, H x^2 ∂G) ≤ area M*(∫ t in s, w t^2) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  obtain ⟨B,m,h⟩ := transition_source_envelope (M:=M) hν hg he hn T
  exact weighted_dual (transition_source_measurable hν hg he) m h
    (show 0≤area M by unfold area; positivity)
    (fun _ hf => gibbs_trace_square hν hg he hn hf T) sub hw

theorem weighted_source_norm {a b : ℝ} (ha : 0≤a) {w : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict (Ioc a b))) :
    let H := fun x => ∫ t in Ioc a b, w t*R t x
    ∃ h : MemLp H 2 G, ‖h.toLp H‖ ≤ (M:ℝ)*‖hw.toLp w‖ := by
  intro H
  obtain ⟨m,h⟩ := weighted_true_source (M:=M) hν hg he hn
    (T:=b.toNNReal) (Ioc_subset_Ioc ha (Real.le_coe_toNNReal b)) hw
  refine ⟨m,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow,real_l2_square m,real_l2_square hw]
  exact h


end
end SlabHeat3D
