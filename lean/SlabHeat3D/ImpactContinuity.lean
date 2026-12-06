import SlabHeat3D.ImpactSymbolBound
import Mathlib.Analysis.Normed.Group.Tannery
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

variable {α : Type*} [TopologicalSpace α] {x : α} {d k X : α → ℝ}

private theorem reflection_cont_at (a : ContinuousAt d x) (b : ContinuousAt k x)
    (hd : 0<d x) :
    ContinuousAt (fun t => wallReflectivity (d t) (k t)) x := by
  have p := band_frequency_pos hd (k x)
  unfold wallReflectivity
  apply ContinuousAt.div
  · unfold bandFrequency; fun_prop
  · unfold bandFrequency; fun_prop
  · positivity

private theorem first_wall_local (b : ContinuousAt k x) (hk : Real.sin (k x)≠0) (s : Bool) :
    ∀ᶠ t in 𝓝 x,firstWall s (k t)=firstWall s (k x) := by
  have c := ((show ContinuousAt (fun t => Real.sin (k t)) x from Real.continuous_sin.continuousAt.comp b).const_mul (waveSign s)).tendsto
  have u : waveSign s*Real.sin (k x)≠0 := mul_ne_zero (by cases s <;> simp [waveSign]) hk
  rcases lt_or_gt_of_ne u with h|h
  · filter_upwards [c.eventually (gt_mem_nhds h)] with t ht
    simp [firstWall,not_lt_of_ge ht.le,not_lt_of_ge h.le]
  · filter_upwards [c.eventually (lt_mem_nhds h)] with t ht
    simp [firstWall,ht,h]

private theorem term_cont_at (a : ContinuousAt d x) (b : ContinuousAt k x)
    (c : ContinuousAt X x) (hd : 0<d x) (hk : Real.sin (k x)≠0)
    (ℓ l q : ℝ) (s : Bool) (i : ℕ) :
    ContinuousAt (fun t => impactTerm (d t) (X t) ℓ (k t) l q s i) x := by
  let w := firstWall s (k x)
  have r := reflection_cont_at a b hd
  have v : ContinuousAt (fun t => normalTravel (d t) (k t)) x := by
    unfold normalTravel
    exact (show ContinuousAt (fun t => Real.sin (k t)) x from Real.continuous_sin.continuousAt.comp b).abs.div (by unfold bandFrequency; fun_prop) (band_frequency_pos hd _).ne'
  have u : ContinuousAt (fun t => (firstSpan w (X t)+i)/normalTravel (d t) (k t)) x := by
    have p : ContinuousAt (fun t => firstSpan w (X t)) x := by
      unfold firstSpan; split <;> fun_prop
    exact (p.add continuousAt_const).div v (normal_travel_pos hd hk).ne'
  have h : ContinuousAt (fun t => impactSign (imageWall w i)*
      portPhase (l/q) (ℓ*((firstSpan w (X t)+i)/normalTravel (d t) (k t)))*
      (((1-wallReflectivity (d t) (k t))*wallReflectivity (d t) (k t)^i/2:ℝ):ℂ)) x := by
    exact (continuousAt_const.mul ((port_phase_cont _).continuousAt.comp
      (continuousAt_const.mul u))).mul (Complex.continuous_ofReal.continuousAt.comp
      (((continuousAt_const.sub r).mul (r.pow i)).div_const _))
  apply h.congr_of_eventuallyEq
  filter_upwards [first_wall_local b hk s] with t ht
  simp only [impactTerm,impactFactor,impactTime,ht,w]

/-- At each non-grazing point a local geometric majorant suffices.
No uniform gap from unit reflectivity is required over the whole torus. -/
theorem impact_symbol_cont_at (a : ContinuousAt d x) (b : ContinuousAt k x)
    (c : ContinuousAt X x) (hd : 0<d x) (hk : Real.sin (k x)≠0)
    (ℓ l q : ℝ) (s : Bool) :
    ContinuousAt (fun t => impactSymbol (d t) (X t) ℓ (k t) l q s) x := by
  obtain ⟨r,hr,h1⟩ := exists_between (wall_reflectivity_lt_one hd hk)
  have rp := (wall_reflectivity_nonneg _ _).trans hr.le
  apply tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one rp h1)
    (fun i => (term_cont_at a b c hd hk ℓ l q s i).tendsto)
  filter_upwards [a.eventually (lt_mem_nhds hd),(show ContinuousAt (fun t => Real.sin (k t)) x from Real.continuous_sin.continuousAt.comp b).eventually_ne hk,
    (reflection_cont_at a b hd).eventually (gt_mem_nhds hr)] with t dt kt rt
  intro i
  rw [impact_term_norm dt kt]
  have u := wall_reflectivity_nonneg (d t) (k t)
  exact (mul_le_of_le_one_left (pow_nonneg u _) (by linarith)).trans
    (pow_le_pow_left₀ u rt.le i)

end
end SlabHeat3D
