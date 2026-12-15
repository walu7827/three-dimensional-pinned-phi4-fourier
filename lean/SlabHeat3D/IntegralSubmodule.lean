import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Operator.Compact

/-! # M3, Proposition pr:gap: integrals of compact operators

Paper (proof of Proposition pr:gap): "The fixed-time kernel is smooth.
Integration and removal of the Poisson width in norm give a compact
operator."

The Bochner integral of an integrable family with values a.e. in a closed
submodule stays in it; for the compact operators this is the integration
step.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter Topology

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem integral_mem_submodule {S : Submodule ℝ E} (hS : IsClosed (S : Set E)) {f : α → E}
    (hf : ∀ᵐ x ∂μ,f x ∈ S) (hfi : Integrable f μ) : (∫ x,f x ∂μ) ∈ S := by
  borelize E
  rcases hfi.aestronglyMeasurable with ⟨g,hgm,hfg⟩
  set s : Set E := insert 0 (range g) ∩ S
  have sep : TopologicalSpace.IsSeparable (insert (0:E) (range g)) := by
    rw [insert_eq]; exact (countable_singleton (0:E)).isSeparable.union hgm.isSeparable_range
  haveI : TopologicalSpace.SeparableSpace s := (sep.mono inter_subset_left).separableSpace
  have h₀ : (0:E) ∈ s := ⟨mem_insert _ _,S.zero_mem⟩
  rw [integral_congr_ae hfg]; rw [integrable_congr hfg] at hfi
  have hg : ∀ᵐ x ∂μ,g x ∈ closure s := by
    filter_upwards [hfg.rw (fun _ y => y ∈ S) hf] with x hx
    exact subset_closure ⟨mem_insert_of_mem _ (mem_range_self _),hx⟩
  set G : ℕ → SimpleFunc α E := SimpleFunc.approxOn _ hgm.measurable s 0 h₀
  have : Tendsto (fun n => (G n).integral μ) atTop (𝓝 <| ∫ x,g x ∂μ) :=
    tendsto_integral_approxOn_of_measurable hfi _ hg _ (integrable_zero _ _ _)
  refine hS.mem_of_tendsto this (Eventually.of_forall fun n => ?_)
  rw [SimpleFunc.integral]
  refine S.sum_mem fun y hy => S.smul_mem _ ?_
  rw [SimpleFunc.mem_range] at hy
  obtain ⟨x,rfl⟩ := hy
  exact (SimpleFunc.approxOn_mem hgm.measurable h₀ n x).2

/-- **The integral of compact operators is compact.** -/
theorem integral_isCompactOperator {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G] {K : α → F →L[ℂ] G}
    (hc : ∀ᵐ x ∂μ,IsCompactOperator (K x)) (hi : Integrable K μ) :
    IsCompactOperator ⇑(∫ x,K x ∂μ : F →L[ℂ] G) := by
  let S : Submodule ℝ (F →L[ℂ] G) :=
    { carrier := {T | IsCompactOperator T}
      zero_mem' := isCompactOperator_zero
      add_mem' := fun ha hb => ha.add hb
      smul_mem' := fun c T hT => by
        change IsCompactOperator ((c:ℂ) • T)
        exact hT.smul (c:ℂ) }
  have hS : IsClosed (S : Set (F →L[ℂ] G)) := isClosed_setOf_isCompactOperator
  exact integral_mem_submodule (S:=S) hS hc hi

end SlabHeat3D
