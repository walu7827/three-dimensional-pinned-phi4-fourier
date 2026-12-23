import SlabHeat3D.M4GrSumLevel

/-!
# M4: the level sum of le:gr-sum with a time-dependent additive error

The second line of le:gr-identities holds on the recursion with the kernel integrated up to
`nr` only (`desc_rec`): for `r<U_*/n` the difference to `T_ret` is not small pointwise, only
after integration over the interval `[0,U_*/n]`. The level inequalities of le:gr-sum are
therefore used with an additive error `η(r)` whose time integral is small: `level_sum_fn`,
`level_sum_bound_fn` and `gr_sum_levels_fn` are `level_sum`, `level_sum_bound` and
`gr_sum_levels` with `(m+1)ηr` replaced by `(m+1)∫_0^rη`.
-/

namespace SlabHeat3D.FiniteMin
open Set intervalIntegral Finset

/-- **The weighted level sum with an error `η(r)`.** -/
theorem level_sum_fn (m : ℕ) (N N' A : ℕ → ℝ → ℝ) (s : ℕ → ℝ) (χ η : ℝ → ℝ) {δ C B : ℝ}
    (hN : ∀ i r,HasDerivAt (N i) (N' i r) r) (hN0 : ∀ i,N i 0=0) (hA : ∀ i r,0 ≤ A i r)
    (hχ : Continuous χ) (hηc : Continuous η) (hδ0 : 0 ≤ δ) (hδ1 : δ<1) (hη : ∀ r,0 ≤ η r)
    (hineq : ∀ i ≤ m,∀ r ∈ Icc 0 B,N' i r/2+s i*N i r+(1-δ)*A i r ≤
      (1+δ)*(if i=0 then 0 else A (i-1) r)+(if i=0 then C*χ r^2 else 0)+η r) :
    ∀ r ∈ Icc 0 B,∑ i ∈ range (m+1),((1-δ)/(1+δ))^i*(N i r/2+s i*∫ u in (0)..r,N i u) ≤
      C*(∫ u in (0)..r,χ u^2)+(m+1)*∫ u in (0)..r,η u := by
  set w : ℕ → ℝ := fun i => ((1-δ)/(1+δ))^i with hwdef
  have hd : 0<1+δ := by linarith
  have w0 : ∀ i,0 ≤ w i := fun i => pow_nonneg (div_nonneg (by linarith) hd.le) _
  have w1 : ∀ i,w i ≤ 1 := fun i => pow_le_one₀ (div_nonneg (by linarith) hd.le)
    ((div_le_one hd).mpr (by linarith))
  have wstep : ∀ i,w (i+1)*(1+δ)=w i*(1-δ) := by
    intro i; simp only [hwdef,pow_succ]; field_simp
  have hNc : ∀ i,Continuous (N i) := fun i =>
    continuous_iff_continuousAt.mpr fun r => (hN i r).continuousAt
  have pt : ∀ r ∈ Icc 0 B,∑ i ∈ range (m+1),w i*(N' i r/2+s i*N i r) ≤ C*χ r^2+(m+1)*η r := by
    intro r hr
    have h1 : ∑ i ∈ range (m+1),w i*(N' i r/2+s i*N i r) ≤
        ∑ i ∈ range (m+1),w i*(((1+δ)*(if i=0 then 0 else A (i-1) r)-(1-δ)*A i r)+
          ((if i=0 then C*χ r^2 else 0)+η r)) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (w0 i)
      have := hineq i (Nat.lt_succ_iff.mp (mem_range.mp hi)) r hr
      linarith
    have h2 := level_telescope m w (fun i => A i r) wstep
    simp only [mul_add,sum_add_distrib] at h1
    rw [h2] at h1
    have h3 : ∑ i ∈ range (m+1),w i*(if i=0 then C*χ r^2 else 0)=C*χ r^2 := by
      rw [sum_eq_single 0 (fun b _ hb => by simp [hb]) (fun h => absurd (mem_range.mpr (Nat.succ_pos m)) h)]
      simp [hwdef]
    have h4 : ∑ i ∈ range (m+1),w i*η r ≤ (m+1)*η r := by
      calc ∑ i ∈ range (m+1),w i*η r ≤ ∑ _i ∈ range (m+1),1*η r :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (w1 i) (hη r)
        _ = (m+1)*η r := by simp
    have h5 : 0 ≤ w m*(1-δ)*A m r := mul_nonneg (mul_nonneg (w0 m) (by linarith)) (hA m r)
    beta_reduce at h1
    have e : ∑ i ∈ range (m+1),w i*(N' i r/2+s i*N i r)=
        ∑ i ∈ range (m+1),w i*(N' i r/2)+∑ i ∈ range (m+1),w i*(s i*N i r) := by
      simp only [mul_add,sum_add_distrib]
    rw [e]
    linarith
  let G : ℝ → ℝ := fun r => ∑ i ∈ range (m+1),w i*(N i r/2+s i*∫ u in (0)..r,N i u)-
    (C*(∫ u in (0)..r,χ u^2)+(m+1)*∫ u in (0)..r,η u)
  have hG : ∀ r,HasDerivAt G (∑ i ∈ range (m+1),w i*(N' i r/2+s i*N i r)-(C*χ r^2+(m+1)*η r)) r := by
    intro r
    have hs : ∀ i,HasDerivAt (fun r => w i*(N i r/2+s i*∫ u in (0)..r,N i u))
        (w i*(N' i r/2+s i*N i r)) r := fun i =>
      (((hN i r).div_const 2).add (((hNc i).integral_hasStrictDerivAt 0 r).hasDerivAt.const_mul (s i))).const_mul (w i)
    have hsum := HasDerivAt.sum (u:=range (m+1)) fun i _ => hs i
    have hχ2 : Continuous fun u => χ u^2 := hχ.pow 2
    have hc := ((hχ2.integral_hasStrictDerivAt 0 r).hasDerivAt.const_mul C).add
      ((hηc.integral_hasStrictDerivAt 0 r).hasDerivAt.const_mul ((m:ℝ)+1))
    convert hsum.sub hc using 1
    · funext r; simp [G]
  have anti : AntitoneOn G (Icc 0 B) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 B)
      (continuous_iff_continuousAt.mpr fun r => (hG r).continuousAt).continuousOn
      (fun r _ => (hG r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Icc] at hr
    rw [(hG r).deriv]
    linarith [pt r (Ioo_subset_Icc_self hr)]
  intro r hr
  have hB : (0:ℝ) ≤ B := hr.1.trans hr.2
  have h := anti ⟨le_refl 0,hB⟩ hr hr.1
  have e0 : G 0=0 := by simp [G,hN0]
  rw [e0] at h
  simp only [G] at h
  linarith

/-- **The display of le:gr-sum with an error `η(r)`.** -/
theorem level_sum_bound_fn (m : ℕ) (N N' A : ℕ → ℝ → ℝ) (s : ℕ → ℝ) (χ η : ℝ → ℝ) {δ C B : ℝ}
    (hN : ∀ i r,HasDerivAt (N i) (N' i r) r) (hN0 : ∀ i,N i 0=0) (hA : ∀ i r,0 ≤ A i r)
    (hNn : ∀ i r,0 ≤ N i r) (hs : ∀ i,0 ≤ s i)
    (hχ : Continuous χ) (hηc : Continuous η) (hδ0 : 0 ≤ δ) (hδ1 : δ<1) (hη : ∀ r,0 ≤ η r)
    (hw : ∀ i ≤ m,1/2 ≤ ((1-δ)/(1+δ))^i)
    (hineq : ∀ i ≤ m,∀ r ∈ Icc 0 B,N' i r/2+s i*N i r+(1-δ)*A i r ≤
      (1+δ)*(if i=0 then 0 else A (i-1) r)+(if i=0 then C*χ r^2 else 0)+η r) :
    ∀ r ∈ Icc 0 B,∑ i ∈ range (m+1),(N i r+2*s i*∫ u in (0)..r,N i u) ≤
      4*(C*(∫ u in (0)..r,χ u^2)+(m+1)*∫ u in (0)..r,η u) := by
  intro r hr
  have h := level_sum_fn m N N' A s χ η hN hN0 hA hχ hηc hδ0 hδ1 hη hineq r hr
  have hI : ∀ i,0 ≤ ∫ u in (0)..r,N i u := fun i =>
    intervalIntegral.integral_nonneg hr.1 fun u _ => hNn i u
  have h' : ∑ i ∈ range (m+1),(1/2)*(N i r/2+s i*∫ u in (0)..r,N i u) ≤
      ∑ i ∈ range (m+1),((1-δ)/(1+δ))^i*(N i r/2+s i*∫ u in (0)..r,N i u) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
      (add_nonneg (div_nonneg (hNn i r) (by norm_num)) (mul_nonneg (hs i) (hI i)))
  have e : ∑ i ∈ range (m+1),(N i r+2*s i*∫ u in (0)..r,N i u)=
      4*∑ i ∈ range (m+1),(1/2)*(N i r/2+s i*∫ u in (0)..r,N i u) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e]; linarith

variable {E : ℕ → Type*} [∀ i,NormedAddCommGroup (E i)] [∀ i,InnerProductSpace ℝ (E i)] [∀ i,CompleteSpace (E i)]
variable (A Pc : ∀ i,E i →L[ℝ] E i) (Rs : ∀ i,E i →L[ℝ] E (i+1)) (b0 : ℝ) (P : ℕ)

/-- **le:gr-sum, the last display, with an error `η(r)`**:
`∑_i(N_i(r)+2s_i∫_0^rN_i)≤4(C∫_0^rχ²+3(m+1)∫_0^rη)`. -/
theorem gr_sum_levels_fn {src : ℝ → E 0} (hs : Continuous src) (s : ℕ → ℝ) (Aw : ℕ → ℝ → ℝ) (χ η : ℝ → ℝ)
    {Cχ δ B : ℝ} (m : ℕ) (hχ : Continuous χ) (hηc : Continuous η) (hs0 : ∀ i,0 ≤ s i) (hA : ∀ i r,0 ≤ Aw i r)
    (hδ0 : 0 ≤ δ) (hδ1 : δ<1) (hη : ∀ r,0 ≤ η r) (hw : ∀ i ≤ m,1/2 ≤ ((1-δ)/(1+δ))^i)
    (hdis : ∀ i (v : E i),inner ℝ v (A i v) ≤ -s i*‖v‖^2)
    (hsrc : ∀ r ∈ Icc 0 B,inner ℝ (sumZ A Pc Rs b0 src P 0 r) (src r) ≤ Cχ*χ r^2+η r)
    (hrise : ∀ r ∈ Icc 0 B,∀ i,inner ℝ (sumZ A Pc Rs b0 src P (i+1) r) (Rs i (sumZ A Pc Rs b0 src P i r)) ≤
      (1+δ)*Aw i r+η r)
    (hins : ∀ r ∈ Icc 0 B,∀ i,b0*inner ℝ (sumZ A Pc Rs b0 src P i r) (Pc i (sumZ A Pc Rs b0 src P i r)) ≤
      -(1-δ)*Aw i r+η r)
    (hlast : ∀ r ∈ Icc 0 B,∀ i,|b0*inner ℝ (sumZ A Pc Rs b0 src P i r) (Pc i (recZ A Pc Rs b0 src i P r))| ≤ η r) :
    ∀ r ∈ Icc 0 B,∑ i ∈ range (m+1),(‖sumZ A Pc Rs b0 src P i r‖^2+2*s i*∫ u in (0)..r,‖sumZ A Pc Rs b0 src P i u‖^2) ≤
      4*(Cχ*(∫ u in (0)..r,χ u^2)+(m+1)*∫ u in (0)..r,3*η u) := by
  refine level_sum_bound_fn m (fun i r => ‖sumZ A Pc Rs b0 src P i r‖^2)
    (fun i r => 2*inner ℝ (sumZ A Pc Rs b0 src P i r) (∑ l ∈ range (P+1),recD A Pc Rs b0 src i l r)) Aw s χ
    (fun r => 3*η r) (fun i r => (sumZ_deriv A Pc Rs b0 P hs i r).norm_sq) (fun i => ?_) hA (fun i r => sq_nonneg _)
    hs0 hχ (continuous_const.mul hηc) hδ0 hδ1 (fun r => by linarith [hη r]) hw
    (fun i _ r hr => gr_sum_level A Pc Rs b0 src P s Aw χ r hdis (hsrc r hr) (hrise r hr)
      (hins r hr) (hlast r hr) i)
  simp [sumZ,recZ_zero]

end SlabHeat3D.FiniteMin
