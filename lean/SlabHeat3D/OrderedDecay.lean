import SlabHeat3D.OrderedScale
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set Filter

/-- Round 4 (27) for the real Round 1 (7) integral itself. -/
theorem ordered_decay {ν δ B A : ℝ} (hν : 0<ν) (hd : 0<δ) (hb : δ≤B) (ha : 0≤A) :
    ∃ E C : ℝ, 0<E ∧ 3*E<ν^4 ∧ 0<C ∧
    ∀ (n M : ℕ) [NeZero M], 1≤n → (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) (z : ℝ), 0<z →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      let X := orderedMiddle U ε z (z*δ*n) (z*B*n)
      |X|≤C*(ε^4*((n:ℝ)+1)*(n:ℝ)^((5:ℝ)/6)) ∧
      ∀ D : ℝ, ε^2*n≤D → |X|≤C*(2*D^2)*(n:ℝ)^(-((1:ℝ)/6)) := by
  obtain ⟨E,C,p,k,q,h⟩ := restricted_scale hν (hd.le.trans hb) ha
  refine ⟨E,C,p,k,q,?_⟩
  intro n M inst hn aspect ε hε he hs z hz
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n from hn)
  have v := h n M hn aspect ε hε he hs (z*δ*n) (z*B*n) z
    (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hz.le) np.le)
    hz (le_of_eq (by ring)) Set.univ MeasurableSet.univ
  simpa only [restricted_all,Complex.norm_real,Real.norm_eq_abs] using v

/-- The actual root exists eventually. For every tolerance, the same tail
works for all measurable cuts, including moving sets and the full graph. -/
theorem ordered_vanishes {ν δ B A α ℓ : ℝ} (hν : 0<ν) (hd : 0<δ) (hb : δ≤B)
    (ha : 0≤A) (hα : 0<α) (hℓ : 0<ℓ)
    {ι : Type*} {l : Filter ι} (n M : ι → ℕ) [∀ i, NeZero (M i)] (ε : ι → ℝ)
    (hn : Tendsto n l atTop) (aspect : ∀ᶠ i in l, (n i:ℝ)≤A*M i)
    (pos : ∀ᶠ i in l, 0≤ε i) (scale : Tendsto (fun i => ε i ^ 2*n i) l (𝓝 ℓ))
    {η : ℝ} (tol : 0<η) :
    ∀ᶠ i in l, ∃ (hε : 0≤ε i) (hs : 3*ε i<ν^4),
      let U := hartreeEnergyRoot (n i) (M i) hν (by norm_num : (0:ℝ)≤1) hε hs
      let z := α*ε i ^ 2
      |orderedMiddle U (ε i) z (z*δ*n i) (z*B*n i)|<η ∧
      ∀ S : Set FiveTimes, MeasurableSet S →
        ‖restrictedMiddle U (ε i) S z (z*δ*n i) (z*B*n i)‖<η := by
  obtain ⟨E,C,p,k,_,h⟩ := restricted_scale hν (hd.le.trans hb) ha
  have nr : Tendsto (fun i => (n i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have r := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp nr).const_mul
    (C*(2*(ℓ+1)^2))
  rw [mul_zero] at r
  filter_upwards [aspect,pos,scale.eventually_const_lt hℓ,
    scale.eventually_lt_const (lt_add_one ℓ),hn.eventually (eventually_ge_atTop 1),
    nr.eventually (eventually_ge_atTop ((ℓ+1)/E^2)),r.eventually_lt_const tol]
    with i a e t u b d v
  have np : 0<(n i:ℝ) := by exact_mod_cast (show 0<n i from b)
  have ep : 0<ε i ^ 2 := pos_of_mul_pos_left t np.le
  have f : ε i≤E := by
    have s := (div_le_iff₀ (by positivity : 0<E^2)).mp d
    have j : ε i ^ 2≤E^2 := le_of_mul_le_mul_right (by nlinarith only [s,u]) np
    nlinarith only [j,p]
  have hs : 3*ε i<ν^4 := by linarith
  refine ⟨e,hs,?_⟩
  intro U z
  have zp : 0<z := mul_pos hα ep
  have bound (S : Set FiveTimes) (m : MeasurableSet S) :
      ‖restrictedMiddle U (ε i) S z (z*δ*n i) (z*B*n i)‖<η :=
    ((h (n i) (M i) b a (ε i) e f hs _ _ z (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb zp.le) np.le)
      zp (le_of_eq (by ring)) S m).2 (ℓ+1) u.le).trans_lt v
  refine ⟨?_,bound⟩
  simpa only [restricted_all,Complex.norm_real,Real.norm_eq_abs] using bound Set.univ MeasurableSet.univ


end
end SlabHeat3D
