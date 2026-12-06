import SlabHeat3D.FieldGraph
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set Filter

/-- In the common Gaussian field the five other contractions stay in
the subtracted term. Only their difference from the full moment vanishes. -/
theorem field_cross_vanishes {ν δ B A α ℓ : ℝ} (hν : 0<ν) (hd : 0<δ) (hb : δ≤B)
    (ha : 0≤A) (hα : 0<α) (hℓ : 0<ℓ)
    {ι : Type*} {l : Filter ι} (n M : ι → ℕ) [∀ i, NeZero (M i)] (ε : ι → ℝ)
    (hn : Tendsto n l atTop) (aspect : ∀ᶠ i in l, (n i:ℝ)≤A*M i)
    (pos : ∀ᶠ i in l, 0≤ε i) (scale : Tendsto (fun i => ε i ^ 2*n i) l (𝓝 ℓ))
    {η : ℝ} (tol : 0<η) :
    ∀ᶠ i in l, ∃ (hε : 0≤ε i) (hs : 3*ε i<ν^4),
      let z := α*ε i ^ 2
      let a := z*δ*n i
      let b := z*B*n i
      let g := fieldGraph (n := n i) (M := M i) hν (by norm_num : (0:ℝ)≤1) hε hs
      let r := remainingGraph (n := n i) (M := M i) hν (by norm_num : (0:ℝ)≤1) hε hs
      IntervalIntegrable (fun y => middleWeight y*graphRecord g (y/z)) volume a b ∧
      IntervalIntegrable (fun y => middleWeight y*graphRecord r (y/z)) volume a b ∧
      |graphAverage g z a b-graphAverage r z a b|<η := by
  filter_upwards [ordered_vanishes hν hd hb ha hα hℓ n M ε hn aspect pos scale tol,
    scale.eventually_const_lt hℓ,hn.eventually (eventually_ge_atTop 1)] with i k p q
  obtain ⟨e,s,v⟩ := k
  refine ⟨e,s,?_⟩
  intro z a b g r
  have np : 0<(n i:ℝ) := by exact_mod_cast (show 0<n i from q)
  have zp : 0<z := mul_pos hα (pos_of_mul_pos_left p np.le)
  have ap : 0<a := mul_pos (mul_pos zp hd) np
  have ab : a≤b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb zp.le) np.le
  refine ⟨graph_average_integrable (field_graph_continuous _ _ _ _) ap ab zp,
    graph_average_integrable (remaining_graph_continuous _ _ _ _) ap ab zp,?_⟩
  unfold g r
  rw [field_middle_difference _ _ _ _ ap ab zp]
  exact v.1


end
end SlabHeat3D
