import SlabHeat3D.BallisticMirrorError

/-!
# Quantitative ballistic truncation: the time window `t≤Bn` enters only through `J`

growing.tex, proof of le:gr-coarse: "The open-slab propagation up to time `(2B_*+2)n` costs
`e^{C(1+B_*)}`: in the reflection expansion of Lemma le:decay take `⌈C(1+B_*)⌉` round trips."
`ballistic_mirror_error_on_narrow_lines` chooses `J` after `B`; here every constant except `J`
and `K` is chosen before `B`, with `J≤c_0(1+B)` and `K≤e^{c_0(1+B)}`.
-/

namespace SlabHeat3D
open Complex Finset MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

/-- `LC^J≤e^{(|log L|+a log max(C,1))(1+B)}` when `J≤a(1+B)`. -/
theorem pow_exp_bound {L C a B : ℝ} {J : ℕ} (hL : 0<L) (hC : 0 ≤ C) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hJ : (J:ℝ) ≤ a*(1+B)) :
    L*C^J ≤ Real.exp ((abs (Real.log L)+a*Real.log (max C 1))*(1+B)) := by
  have hC1 : 1 ≤ max C 1 := le_max_right _ _
  have hl0 : 0 ≤ Real.log (max C 1) := Real.log_nonneg hC1
  have h1 : C^J ≤ (max C 1)^J := pow_le_pow_left₀ hC (le_max_left _ _) J
  have h2 : (max C 1)^J=Real.exp (J*Real.log (max C 1)) := by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity : (0:ℝ)<max C 1)]
  have h3 : L=Real.exp (Real.log L) := (Real.exp_log hL).symm
  have h4 : Real.log L ≤ abs (Real.log L)*(1+B) := by
    have := le_abs_self (Real.log L); nlinarith [abs_nonneg (Real.log L)]
  have h5 : (J:ℝ)*Real.log (max C 1) ≤ a*(1+B)*Real.log (max C 1) := mul_le_mul_of_nonneg_right hJ hl0
  calc L*C^J ≤ L*(max C 1)^J := mul_le_mul_of_nonneg_left h1 hL.le
    _ = Real.exp (Real.log L+J*Real.log (max C 1)) := by rw [h2,Real.exp_add,← h3]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

/-- **The round-trip order with `J` explicit**: `J=⌈(ηB+1)/(-log q)⌉+1≤a(1+B)`. -/
theorem ballistic_round_trip_order_q {η q : ℝ} (he : 0<η) (hq : 0<q) (q1 : q<1) :
    ∃ a : ℝ,0 ≤ a ∧ ∀ B : ℝ,0 ≤ B → ∃ J : ℕ,0<J ∧ (J:ℝ) ≤ a*(1+B) ∧ ∀ (n : ℕ) (t : ℝ),t≤B*n →
    Real.exp (η*t)*(q^(2*n-4*(n/5)))^J≤Real.exp (-(n:ℝ)) := by
  have neg := Real.log_neg hq q1
  have lp : 0 < -Real.log q := neg_pos.mpr neg
  refine ⟨(η+1)/(-Real.log q)+2,by positivity,fun B hB => ?_⟩
  set j := ⌈(η*B+1)/(-Real.log q)⌉₊
  have hj : (η*B+1)/(-Real.log q) ≤ j := Nat.le_ceil _
  have hj2 : (j:ℝ) < (η*B+1)/(-Real.log q)+1 := Nat.ceil_lt_add_one (by positivity)
  let J := j+1
  have js : η*B+1≤(J:ℝ)*(-Real.log q) := by
    apply (div_le_iff₀ lp).mp; exact hj.trans (by dsimp only [J]; push_cast; linarith)
  refine ⟨J,by dsimp only [J]; omega,?_,?_⟩
  · have e1 : (η*B+1)/(-Real.log q) ≤ (η+1)/(-Real.log q)*(1+B) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith) lp.le
    have : (J:ℝ)=j+1 := by dsimp only [J]; push_cast; ring
    rw [this]; nlinarith
  intro n t ht
  have p := pow_le_pow_of_le_one hq.le q1.le (by omega : n≤2*n-4*(n/5))
  have id : (q^n)^J=Real.exp (((J:ℝ)*(n:ℝ))*Real.log q) := by
    rw [mul_assoc,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hq]
  calc
    _ ≤ Real.exp (η*t)*(q^n)^J := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) p _) (Real.exp_pos _).le
    _ = Real.exp (η*t+((J:ℝ)*(n:ℝ))*Real.log q) := by rw [id,Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left ht he.le,mul_le_mul_of_nonneg_right js (Nat.cast_nonneg n)])

/-- **Ballistic truncation, quantitative in the time window.** -/
theorem ballistic_mirror_error_on_narrow_lines_q {ν : ℝ} (hν : 0<ν) :
    ∃ σ : ℝ,0<σ ∧ ∀ η : ℝ,0<η → η≤σ →
    ∃ E c0 : ℝ,0<E ∧ 3*E<ν^4 ∧ 0 ≤ c0 ∧ ∃ N : ℕ,∀ B : ℝ,0 ≤ B →
    ∃ K : ℝ,0<K ∧ K ≤ Real.exp (c0*(1+B)) ∧ ∃ J : ℕ,0<J ∧ (J:ℝ) ≤ c0*(1+B) ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
    (k : Face M) (i j : Fin (n+1)) (t : ℝ), 0≤t → t≤B*n →
    let d := slabBulkMass hν hε hs n M k
    let err := fun z ρ => (slabModePencil hν hε hs n M k z)⁻¹ i j-finiteMirrorGreen hν hε hs n M k z ρ i j J
    (∀ ρ,ρ≠0 → ‖ρ‖≤1 → bulkRelation d 0 ρ → ‖err 0 ρ‖≤K*Real.exp (-(n:ℝ))) ∧
    ∀ (x y : ℝ), |x|=η → ∀ ρ,ρ≠0 → ‖ρ‖≤1 → bulkRelation d (verticalPoint x y) ρ →
    ‖Complex.exp (verticalPoint x y*t)*err (verticalPoint x y) ρ/verticalPoint x y‖≤
      K*Real.exp (-(n:ℝ))*(1+y^2)⁻¹ := by
  obtain ⟨σ,sp,choose⟩ := uniform_mirror_green_error_on_narrow_lines hν
  refine ⟨σ,sp,?_⟩
  intro η he inside
  obtain ⟨E,C,L,q,hE,small,hC,hL,hq,q1,N,approx⟩ := choose η he inside
  obtain ⟨a,ha,ord⟩ := ballistic_round_trip_order_q he hq q1
  set L' := L*(1+η⁻¹)
  have hL' : 0<L' := by positivity
  set c0 := (abs (Real.log L')+a*Real.log (max C 1))+a
  have hl0 : 0 ≤ Real.log (max C 1) := Real.log_nonneg (le_max_right _ _)
  refine ⟨E,c0,hE,small,by positivity,N,fun B hB => ?_⟩
  obtain ⟨J,jp,hJ,order⟩ := ord B hB
  let K₀ := L*C^J
  let K := K₀*(1+η⁻¹)
  have k0 : 0<K₀ := by dsimp only [K₀]; positivity
  have kp : 0<K := by dsimp only [K]; positivity
  have hKb : K ≤ Real.exp (c0*(1+B)) := by
    have h := pow_exp_bound hL' hC.le ha hB hJ
    have e : K=L'*C^J := by dsimp only [K,K₀,L']; ring
    rw [e]; refine h.trans (Real.exp_le_exp.mpr ?_)
    have : 0 ≤ a*(1+B) := by positivity
    simp only [c0]; nlinarith
  have hJb : (J:ℝ) ≤ c0*(1+B) := hJ.trans (by
    have : 0 ≤ (abs (Real.log L')+a*Real.log (max C 1))*(1+B) := by positivity
    simp only [c0]; nlinarith)
  refine ⟨K,kp,hKb,J,jp,hJb,?_⟩
  intro n M inst hn ε hε heps hs k i j t ht htime d err
  have num (z ρ : ℂ) (line : |z.re|=η ∨ z=0) (hρ : ρ≠0) (hr : ‖ρ‖≤1) (rel : bulkRelation d z ρ)
      (s : ℝ) (hs' : s≤B*n) :
      Real.exp (η*s)*((1+‖z‖)^2*‖err z ρ‖)≤K₀*Real.exp (-(n:ℝ)) := by
    have b := (approx n M hn ε hε heps hs k z ρ line hρ hr rel).2 i j J
    have p := mul_le_mul_of_nonneg_left b (Real.exp_pos (η*s)).le
    rw [mul_pow] at p
    calc
      _ ≤ _ := p
      _ = K₀*(Real.exp (η*s)*(q^(2*n-4*(n/5)))^J) := by dsimp only [K₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (order n s hs') k0.le
  constructor
  · intro ρ hρ hr rel
    have b := num 0 ρ (Or.inr rfl) hρ hr rel 0 (by positivity)
    have kk : K₀≤K := by dsimp only [K]; have := inv_pos.mpr he; nlinarith only [mul_nonneg k0.le this.le]
    simpa using b.trans (mul_le_mul_of_nonneg_right kk (Real.exp_pos _).le)
  · intro x y hx ρ hρ hr rel
    let z := verticalPoint x y
    have b := num z ρ (Or.inl hx) hρ hr rel t htime
    have xl : η≤‖z‖ := hx ▸ (Complex.abs_re_le_norm z)
    have im : |y|≤‖z‖ := Complex.abs_im_le_norm z
    have yb : 1+y^2≤(1+‖z‖)^2 := by
      nlinarith only [sq_abs y,mul_le_mul im im (abs_nonneg _) (norm_nonneg z),norm_nonneg z]
    have yp : 0<1+y^2 := by positivity
    have eb : ‖Complex.exp (z*t)‖≤Real.exp (η*t) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      exact mul_le_mul_of_nonneg_right ((le_abs_self x).trans_eq hx) ht
    change ‖Complex.exp (z*t)*err z ρ/z‖≤_
    rw [norm_div,norm_mul,←div_eq_mul_inv]; apply (le_div_iff₀ yp).mpr
    have prod : ‖Complex.exp (z*t)‖*‖err z ρ‖*(1+y^2)≤K₀*Real.exp (-(n:ℝ)) := by
      calc
        _ ≤ Real.exp (η*t)*‖err z ρ‖*(1+‖z‖)^2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right eb (norm_nonneg _)) yb yp.le (by positivity)
        _ = Real.exp (η*t)*((1+‖z‖)^2*‖err z ρ‖) := by ring
        _ ≤ _ := b
    rw [div_mul_eq_mul_div]; apply (div_le_iff₀ (he.trans_le xl)).mpr
    have kk : K₀≤K*‖z‖ := by
      have l : K₀≤K*η := by dsimp only [K]; field_simp; linarith only [he]
      exact l.trans (mul_le_mul_of_nonneg_left xl kp.le)
    calc
      _ ≤ _ := prod
      _ ≤ (K*‖z‖)*Real.exp (-(n:ℝ)) := mul_le_mul_of_nonneg_right kk (Real.exp_pos _).le
      _ = _ := by ring

end
end SlabHeat3D
