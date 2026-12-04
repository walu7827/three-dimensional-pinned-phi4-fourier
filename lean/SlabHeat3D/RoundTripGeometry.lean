import SlabHeat3D.VerticalRootGap
import SlabHeat3D.PhysicalFaceBounds
namespace SlabHeat3D
open Complex Finset Filter
open scoped BigOperators Topology
noncomputable section

theorem mirror_round_trip_bound {n R : ℕ} (hR : 4*R≤2*n) {A B ρ : ℂ} {δ C : ℝ}
    (hd : 0<δ) (hA : δ≤‖A‖) (hB : ‖ρ^(2*R)*B‖≤C) :
    ‖(B/A)^2*ρ^(2*n)‖≤(C/δ)^2*‖ρ‖^(2*n-4*R) := by
  have e : ρ^(2*n)=(ρ^(2*R))^2*ρ^(2*n-4*R) := by rw [←pow_mul,←pow_add]; congr 1; omega
  rw [e,show (B/A)^2*((ρ^(2*R))^2*ρ^(2*n-4*R))=((ρ^(2*R)*B)/A)^2*ρ^(2*n-4*R) by ring,norm_mul,norm_pow,norm_div,norm_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact (div_le_div_of_nonneg_right hB (norm_nonneg _)).trans (div_le_div_of_nonneg_left ((norm_nonneg _).trans hB) hd hA)

theorem geometric_round_trip_error {Q : ℂ} (h : ‖Q‖≤1/2) (J : ℕ) :
    ‖(1-Q)⁻¹-∑ r ∈ range J,Q^r‖≤2*‖Q‖^J := by
  have lo : 1/2≤‖1-Q‖ := by have := norm_sub_norm_le (1:ℂ) Q; rw [norm_one] at this; linarith
  have nz : (1-Q)≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) lo)
  have id : (1-Q)⁻¹-∑ r ∈ range J,Q^r=Q^J/(1-Q) := by
    apply (eq_div_iff nz).mpr
    have g := geom_sum_mul Q J
    rw [sub_mul,inv_mul_cancel₀ nz]; linear_combination g
  rw [id,norm_div,norm_pow]; apply (div_le_iff₀ (norm_pos_iff.mpr nz)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left lo (pow_nonneg (norm_nonneg Q) J)]

theorem geometric_long_slab {q C : ℝ} (hq : 0<q) (h1 : q<1) (hC : 0≤C) :
    ∃ N : ℕ, ∀ n≥N,C*q^(2*n-4*(n/5))≤1/2 := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1).const_mul C
  have lim : Tendsto (fun n : ℕ => C*q^n) atTop (𝓝 0) := by simpa using t
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually_lt_const (by norm_num : (0:ℝ)<1/2))
  refine ⟨N,?_⟩; intro n hn
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le h1.le (by omega : n≤2*n-4*(n/5))) hC).trans (hN n hn).le

theorem physical_round_trip_estimate {ν : ℝ} (hν : 0<ν) :
    ∃ η E C q : ℝ,0<η ∧ 0<E ∧ 3*E<ν^4 ∧ 0<C ∧ 0<q ∧ q<1 ∧
      ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
        (k : Face M) (z ρ : ℂ), |z.re|≤η → ρ≠0 → ‖ρ‖≤1 → bulkRelation (slabBulkMass hν hε hs n M k) z ρ →
        let Q := slabRoundTrip hν hε hs n M k z ρ
        ‖Q‖≤C*‖ρ‖^(2*n-4*(n/5)) ∧ ((|z.re|=η ∨ z=0) → ‖ρ‖≤q) := by
  obtain ⟨η,E,δ,T,he,hE,hsE,hδ,hT,bound⟩ := physical_face_scattering_strip hν
  obtain ⟨q,hq,h1,gap⟩ := uniform_vertical_root_gap (sq_pos_of_pos hν) he
  refine ⟨η,E,(T/δ)^2,q,he,hE,hsE,by positivity,hq,h1,?_⟩
  intro n M inst ε hε se hs k z ρ strip hρ hu rel Q
  obtain ⟨a,_,b,_⟩ := bound n M ε hε se hs k z ρ strip hρ hu rel
  refine ⟨mirror_round_trip_bound (by omega : 4*(n/5)≤2*n) hδ a b,?_⟩
  intro line
  exact gap _ (physical_background_interval (n:=n) hν hε se hs k).1 z ρ (line.imp (fun e => e.ge) id) hu rel

end
end SlabHeat3D
