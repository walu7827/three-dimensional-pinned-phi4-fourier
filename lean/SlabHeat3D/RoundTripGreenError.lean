import SlabHeat3D.MirrorRoundTripKernel
namespace SlabHeat3D
open Complex Finset
open scoped BigOperators
noncomputable section

theorem weighted_root_frequency {d D : ℝ} (hd : 0≤d) (hD : d≤D) {z ρ : ℂ}
    (hρ : ρ≠0) (hr : ‖ρ‖≤1) (rel : bulkRelation d z ρ) :
    (1+‖z‖)^2*‖ρ‖≤2*(5+D) := by
  have hz := bulk_frequency_bound hd hρ hr rel
  nlinarith only [hz,hD,hr,mul_nonneg (sq_nonneg (‖z‖-1)) (norm_nonneg ρ)]

theorem mirror_numerator_bound {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
    {n M : ℕ} [NeZero M] (k : Face M) (z ρ : ℂ) {δ U : ℝ} (hd : 0<δ) (hu : 0<U)
    (hr : ‖ρ‖≤1) (ha : δ≤‖slabFaceA hν hε hs n M k z ρ‖)
    (bound : ∀ j,j≤n → ‖scaledTransfer ρ (slabTransfer hν hε hs n M k z) j‖≤U)
    (i j : Fin (n+1)) :
    ‖slabNumerator hν hε hs n M k z ρ i j‖≤‖ρ‖*(2*U^2/δ^2) := by
  let l := min i.val j.val
  let r := max i.val j.val
  let w := scaledTransfer ρ (slabTransfer hν hε hs n M k z)
  let A := slabFaceA hν hε hs n M k z ρ
  have lN : l≤n := (min_le_left ..).trans (Nat.le_of_lt_succ i.isLt)
  have fac : ‖1-ρ^2‖≤2 := (norm_sub_le _ _).trans (by rw [norm_one,norm_pow]; nlinarith only [mul_le_mul hr hr (norm_nonneg ρ) zero_le_one])
  have p : ‖ρ‖^(r-l)≤1 := pow_le_one₀ (norm_nonneg _) hr
  have H : ‖ρ‖*‖1-ρ^2‖*(‖ρ‖^(r-l)*‖w l‖*‖w (n-r)‖)≤‖ρ‖*2*(1*U*U) :=
    mul_le_mul (mul_le_mul_of_nonneg_left fac (norm_nonneg ρ))
      (mul_le_mul (mul_le_mul p (bound l lN) (norm_nonneg _) zero_le_one)
        (bound _ (Nat.sub_le n r)) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  change ‖ρ*(1-ρ^2)*(ρ^(r-l)*w l*w (n-r))/A^2‖≤_
  simp only [norm_div,norm_mul,norm_pow]
  calc
    _ ≤ (‖ρ‖*2*(1*U*U))/‖A‖^2 := div_le_div_of_nonneg_right H (sq_nonneg _)
    _ ≤ (‖ρ‖*2*(1*U*U))/δ^2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le ha _)
    _ = _ := by ring

/-- Long slabs on both vertical contours and at zero. The error bound is for
entries of the inverse physical pencil, with all sizes and modes quantified. -/
theorem uniform_mirror_green_error_on_narrow_lines {ν : ℝ} (hν : 0<ν) :
    ∃ σ : ℝ,0<σ ∧ ∀ η : ℝ,0<η → η≤σ →
    ∃ E C L q : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<C ∧ 0<L ∧ 0<q ∧ q<1 ∧
    ∃ N : ℕ,∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
    (k : Face M) (z ρ : ℂ), (|z.re|=η ∨ z=0) → ρ≠0 → ‖ρ‖≤1 → bulkRelation (slabBulkMass hν hε hs n M k) z ρ →
    let W := slabModePencil hν hε hs n M k z
    IsUnit W ∧ ∀ (i j : Fin (n+1)) (J : ℕ),
    (1+‖z‖)^2*‖W⁻¹ i j-finiteMirrorGreen hν hε hs n M k z ρ i j J‖≤L*(C*q^(2*n-4*(n/5)))^J := by
  obtain ⟨σ,sp,choose⟩ := physical_contour_bounds_on_narrow_lines hν
  refine ⟨σ,sp,?_⟩
  intro η he inside
  obtain ⟨E,δ,C,U,q,ep,sm,dp,cp,up,qp,q1,bound⟩ := choose η he inside
  let D := ν^2+3*E*(1/ν^2)+8
  let L := (2*(5+D))*(2*U^2/δ^2)*2
  have lp : 0<L := by dsimp only [L,D]; positivity
  obtain ⟨N,hN⟩ := geometric_long_slab qp q1 cp.le
  refine ⟨E,C,L,q,ep,sm,cp,lp,qp,q1,N+1,?_⟩
  intro n M inst hn ε hε hE hs k z ρ line hρ hr rel W
  obtain ⟨_,ha,hQ,transfer⟩ := bound n M ε hε hE hs k z ρ line hρ hr rel
  let Q := slabRoundTrip hν hε hs n M k z ρ
  have small : ‖Q‖≤1/2 := hQ.trans (hN n (by omega))
  have nzQ : 1-Q≠0 := by
    intro h; have qeq := sub_eq_zero.mp h; rw [←qeq,norm_one] at small; norm_num at small
  obtain ⟨hi,entry⟩ := physical_mirror_kernel hν hε hs (by omega : 0<n) k z ρ hρ rel (norm_pos_iff.mp (dp.trans_le ha)) nzQ
  refine ⟨hi,?_⟩; intro i j J
  let F := slabNumerator hν hε hs n M k z ρ i j
  have er : ‖W⁻¹ i j-finiteMirrorGreen hν hε hs n M k z ρ i j J‖≤‖F‖*(2*‖Q‖^J) := by
    rw [entry]; unfold finiteMirrorGreen; rw [←mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (geometric_round_trip_error small J) (norm_nonneg _)
  have di := physical_background_interval (n:=n) hν hε hE hs k
  have freq := weighted_root_frequency ((sq_nonneg ν).trans di.1) di.2 hρ hr rel
  have f := mirror_numerator_bound hν hε hs k z ρ dp up hr ha transfer i j
  have wF : (1+‖z‖)^2*‖F‖≤(2*(5+D))*(2*U^2/δ^2) := by
    calc
      _ ≤ (1+‖z‖)^2*(‖ρ‖*(2*U^2/δ^2)) := mul_le_mul_of_nonneg_left f (sq_nonneg _)
      _ = ((1+‖z‖)^2*‖ρ‖)*(2*U^2/δ^2) := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right freq (by positivity)
  calc
    _ ≤ (1+‖z‖)^2*(‖F‖*(2*‖Q‖^J)) := mul_le_mul_of_nonneg_left er (sq_nonneg _)
    _ = ((1+‖z‖)^2*‖F‖)*(2*‖Q‖^J) := (mul_assoc ..).symm
    _ ≤ (2*(5+D))*(2*U^2/δ^2)*(2*(C*q^(2*n-4*(n/5)))^J) :=
      mul_le_mul wF (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQ _) (by norm_num)) (by positivity) (by positivity)
    _ = _ := by dsimp only [L]; ring

theorem uniform_mirror_green_error {ν : ℝ} (hν : 0<ν) :
    ∃ η E C L q : ℝ,0<η ∧ 0<E ∧ 3*E<ν^4 ∧ 0<C ∧ 0<L ∧ 0<q ∧ q<1 ∧
    ∃ N : ℕ,∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
    (k : Face M) (z ρ : ℂ), (|z.re|=η ∨ z=0) → ρ≠0 → ‖ρ‖≤1 → bulkRelation (slabBulkMass hν hε hs n M k) z ρ →
    let W := slabModePencil hν hε hs n M k z
    IsUnit W ∧ ∀ (i j : Fin (n+1)) (J : ℕ),
    (1+‖z‖)^2*‖W⁻¹ i j-finiteMirrorGreen hν hε hs n M k z ρ i j J‖≤L*(C*q^(2*n-4*(n/5)))^J := by
  obtain ⟨σ,sp,choose⟩ := uniform_mirror_green_error_on_narrow_lines hν
  obtain ⟨E,C,L,q,data⟩ := choose σ sp le_rfl
  exact ⟨σ,E,C,L,q,sp,data⟩

end
end SlabHeat3D
