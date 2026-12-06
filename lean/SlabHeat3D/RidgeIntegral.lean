import SlabHeat3D.RidgeStability
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

theorem sixth_rate {n : ℕ} (lo : 2≤n) (hi : n≤6) {M t : ℝ} (hm : 0<M) (ht : 1≤t) :
    oscRate n M t≤(1+oscCost n*M^(1/(n:ℝ)))*t^(-((1:ℝ)/6)) := by
  have p : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have q : (n:ℝ)≤6 := by exact_mod_cast hi
  have a : -(1/(n:ℝ))≤-((1:ℝ)/6) := neg_le_neg (one_div_le_one_div_of_le p q)
  have c := mul_nonneg (osc_cost_nonneg n) (by positivity : 0≤M^(1/(n:ℝ)))
  have b := Real.rpow_le_rpow_of_exponent_le ht a
  have pos : 0<t := by linarith
  exact (mul_le_mul_of_nonneg_left b c).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))

/-- A single frame, graph, order, neighborhood and cost for all nearby
masses, velocities, subintervals and complex weights. -/
structure RidgeEstimate (b : Control) (z e d k : RealTriple) (g : LinePoint → Direction)
    (n : ℕ) (δ M K : ℝ) : Prop where
  frame : RegularFrame b.1 z e d k
  graph : CriticalGraph b z e d k g
  order : 2≤n ∧ n≤6
  positive : 0<δ ∧ 0<M ∧ 0<K
  local_data : ∀ u : Control, dist u b≤δ → ∀ s : ℝ, |s|≤δ →
    let y := ridgeAngle z e d k g (u,s)
    ContDiffAt ℝ ⊤ g (u,s) ∧ first u.1 u.2 y e=0 ∧ first u.1 u.2 y d=0 ∧
    HessianPlane u.1 y e d ∧ 1≤M*|lineD n (fun r => ridgePhase z e d k g (u,r)) s|
  integral : ∀ u : Control, dist u b≤δ → ∀ a c t : ℝ, -δ≤a → a≤c → c≤δ → 1≤t →
    ∀ w : ℝ → ℂ, (∀ s ∈ Icc a c, ContDiffAt ℝ 1 w s) →
    ‖∫ s in a..c, carrier t (ridgePhase z e d k g (u,s))*w s‖≤
      K*t^(-((1:ℝ)/6))*lineBudget a c w

theorem ridge_estimate {m : ℝ} (hm : 0<m) {v z : RealTriple}
    (hv : Stationary m v z) (rank : ¬SmallRank m z) :
    ∃ e d k g n δ M K, RidgeEstimate (m,v) z e d k g n δ M K := by
  obtain ⟨e,d,k,frame⟩ := regular_frame rank
  obtain ⟨g,h⟩ := critical_graph hm hv frame.toHessianPlane k
  obtain ⟨n,lo,hi,nz⟩ := ridge_order hm hv rank frame h
  obtain ⟨M,p,stable⟩ := stable_line_order (h.phase_smooth hm) nz
  let P := fun q : LinePoint => (q.1,ridgeAngle z e d k g q)
  have lim : Tendsto P (𝓝 ((m,v),0)) (𝓝 ((m,v),z)) := by
    have c : ContinuousAt P ((m,v),0) := continuousAt_fst.prodMk h.angles.continuousAt
    simpa only [P,h.center] using c.tendsto
  have plane := lim.eventually (frame.toHessianPlane.stable hm)
  obtain ⟨r,pr,near⟩ := Metric.eventually_nhds_iff.mp
    ((h.smooth.eventually (by simp)).and (h.critical.and (plane.and stable)))
  have localGood (u : Control) (hu : dist u (m,v)≤r/2) (s : ℝ) (hs : |s|≤r/2) :=
    near (y := (u,s)) (by
      rw [Prod.dist_eq,dist_zero_right,Real.norm_eq_abs]
      exact (max_le hu hs).trans_lt (by linarith))
  have cost := mul_nonneg (osc_cost_nonneg n) (by positivity : 0≤M^(1/(n:ℝ)))
  refine ⟨e,d,k,g,n,r/2,M,1+oscCost n*M^(1/(n:ℝ)),frame,h,⟨lo,hi⟩,
    ⟨by positivity,p,by linarith only [cost]⟩,?_,?_⟩
  · intro u hu s hs y
    obtain ⟨sm,⟨i,j⟩,q,_,b⟩ := localGood u hu s hs
    exact ⟨sm,i,j,q,b⟩
  intro u hu a c t l ac d' ht w hw
  have good (s) (hs : s ∈ Icc a c) :=
    (localGood u hu s (abs_le.mpr ⟨l.trans hs.1,hs.2.trans d'⟩)).2.2.2
  exact (weighted_oscillation lo ac p (by linarith : 0<t)
    (fun s hs => (good s hs).1) (fun s hs => (good s hs).2) hw).trans
      (mul_le_mul_of_nonneg_right (sixth_rate lo hi p ht) (line_budget_nonneg ac w))

theorem OffCorners.stationary_estimate {a b m : ℝ} (ha : 0<a) {w : AngularPoint → ℂ}
    (h : OffCorners a b w) (hm : m ∈ Icc a b) {v z : RealTriple}
    (hz : z ∈ angleCube) (hw : ((m,v),z) ∈ tsupport w) (hv : Stationary m v z) :
    ∃ e d k g n δ M K, RidgeEstimate (m,v) z e d k g n δ M K :=
  ridge_estimate (ha.trans_le hm.1) hv (fun rank => h.away ((m,v),z) ⟨hm,hz,hv,rank⟩ hw)

end Dispersion

end
end SlabHeat3D
