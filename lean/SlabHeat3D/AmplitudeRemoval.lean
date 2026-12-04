import SlabHeat3D.TripleAverage
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

theorem continuous_strip_trace {r K : ℝ} (rp : 0<r) (kp : 0≤K)
    {f : AngleTripleFn} (hf : TripleStrip r K f) : Continuous (realTrace f) := by
  rw [Metric.continuous_iff]
  intro z ε ep
  obtain ⟨S,c,_,h⟩ := bounded_amplitude_polynomials rp kp hf (show 0<ε/4 by positivity)
  let P := fun z => ∑ k ∈ S,c k*character3 k z
  have pc : Continuous P := continuous_finset_sum _ (fun k _ => continuous_const.mul (continuous_character3 k))
  obtain ⟨δ,dp,b⟩ := Metric.continuous_iff.mp pc z (ε/2) (by positivity)
  refine ⟨δ,dp,?_⟩
  intro w hw
  apply lt_of_le_of_lt (dist_triangle4 _ (P w) (P z) _)
  have e (u) : dist (realTrace f u) (P u)≤ε/4 := by rw [dist_eq_norm]; exact h u
  linarith only [e w,e z,b w hw,dist_comm (P z) (realTrace f z)]

/-- The scalar bound must cover all integer shifts. No derivatives of
the time oscillation enter the price of removing the amplitude. -/
theorem remove_periodic_amplitude {r K D : ℝ} (rp : 0<r) (kp : 0≤K) (dp : 0≤D)
    {f : AngleTripleFn} (hf : TripleStrip r K f)
    {g : RealTriple → ℂ} (gc : Continuous g) (unit : ∀ z,‖g z‖=1)
    (bare : ∀ k,‖tripleAverage (fun z => character3 k z*g z)‖≤D) (q : FrequencyTriple) :
    ‖tripleAverage (fun z => character3 q z*g z*realTrace f z)‖≤K*spectralMass r^3*D := by
  apply le_of_forall_pos_le_add
  intro ε ep
  obtain ⟨S,c,cm,approx⟩ := bounded_amplitude_polynomials rp kp hf ep
  let F := fun z => character3 q z*g z*realTrace f z
  let G := fun k z => c k*(character3 (q+k) z*g z)
  have fc : Continuous F := ((continuous_character3 q).mul gc).mul (continuous_strip_trace rp kp hf)
  have cont (k) : Continuous (G k) := continuous_const.mul ((continuous_character3 _).mul gc)
  let P := fun z => ∑ k ∈ S,G k z
  have pc : Continuous P := continuous_finset_sum _ (fun k _ => cont k)
  have close : ‖tripleAverage F-tripleAverage P‖≤ε := by
    apply triple_average_dist fc pc
    intro z
    have e : P z=character3 q z*g z*(∑ k ∈ S,c k*character3 k z) := by
      rw [mul_sum]
      apply sum_congr rfl; intro k _
      unfold G; rw [character3_add]; ring
    unfold F
    rw [e,←mul_sub,norm_mul,norm_mul,character3_norm,unit,one_mul,one_mul]
    exact approx z
  have est : ‖tripleAverage P‖≤K*spectralMass r^3*D := by
    rw [show tripleAverage P=_ from triple_average_sum S G cont]
    apply (norm_sum_le _ _).trans
    have h (k) : ‖tripleAverage (G k)‖≤‖c k‖*D := by
      unfold G; rw [triple_average_const_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (bare _) (norm_nonneg _)
    apply (sum_le_sum (fun k _ => h k)).trans
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right cm dp
  change ‖tripleAverage F‖≤_
  linarith only [close,est,norm_sub_norm_le (tripleAverage F) (tripleAverage P)]

end
end SlabHeat3D
