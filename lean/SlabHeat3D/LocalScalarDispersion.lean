import SlabHeat3D.HartreeScalarPeak
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

/-- The remaining oscillatory estimate. Only the constant amplitude,
one sign, bounded velocities, t ≥ 1 and a one-sided neighborhood of
the unperturbed squared pinning are requested. This definition asserts
no such estimate. -/
def LocalScalarDispersion (ν : ℝ) : Prop :=
  ∀ R : ℝ,0<R → ∃ η K : ℝ,0<η ∧ 0<K ∧
    ∀ m∈Set.Icc (ν^2) (ν^2+η),∀ t : ℝ,1≤t → ∀ k : FrequencyTriple,
      boundedVelocity R t k →
        (1+t)^((7:ℝ)/6)*‖scalarKernel m (-1) t k‖≤K

private theorem peak_weighted {R m t K : ℝ} (rp : 0<R) (ht : 0≤t) (kp : 0<K)
    (h : 1≤t → ∀ k,boundedVelocity R t k → dispersionWeight t*‖scalarKernel m (-1) t k‖≤K) :
    dispersionWeight t*scalarPeak R m t≤K+dispersionWeight 1 := by
  have wp := dispersion_weight_pos ht
  by_cases long : 1≤t
  · apply le_add_of_le_of_nonneg _ (dispersion_weight_pos zero_le_one).le
    rw [mul_comm,←le_div_iff₀ wp]
    exact scalar_peak_le rp.le ht (fun k hk =>
      (le_div_iff₀ wp).mpr (by rw [mul_comm]; exact h long k hk))
  · have small := scalar_peak_le (m:=m) rp.le ht (fun k _ => scalar_kernel_unit_bound _ _ _ k)
    exact le_add_of_nonneg_of_le kp.le ((mul_le_of_le_one_right wp.le small).trans
      (dispersion_weight_mono ht (lt_of_not_ge long).le))

/-- R4 (26), conditional only on the local scalar dispersion estimate.
The position maximum is over the original uncut Hartree slab, including
all boundary sites and both transverse coordinates. -/
theorem position_decay_of_local_scalar {ν B A : ℝ} (hν : 0<ν) (hb : 0≤B) (ha : 0≤A)
    (disp : LocalScalarDispersion ν) :
    ∃ E C : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<C ∧
    ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) (t : ℝ),0≤t → t≤B*n →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)) := by
  obtain ⟨R,rp,h⟩ := hartree_scalar_peak hν hb ha
  obtain ⟨η,K,ep,kp,d⟩ := disp R rp
  obtain ⟨E,C,pos,sm,cp,b⟩ := h η ep
  have w := dispersion_weight_pos zero_le_one
  refine ⟨E,C*(1+(K+dispersionWeight 1)),pos,sm,by positivity,?_⟩
  intro n M inst aspect ε hε he hs t ht hw U
  obtain ⟨hm,g⟩ := b n M aspect ε hε he hs t ht hw
  have e := peak_weighted rp ht kp (d _ hm t)
  have u := g.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl e) cp.le)
  rw [Real.rpow_neg (by positivity : 0≤1+t),←div_eq_mul_inv]
  apply (le_div_iff₀ (dispersion_weight_pos ht)).mpr
  rw [mul_comm]
  exact u

end
end SlabHeat3D
