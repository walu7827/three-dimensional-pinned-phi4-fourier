import SlabHeat3D.M4RetCut3

/-!
# M4, le:dir-return: one leg, the cut three-link periodic return against a diagonal multiplier

As in `cut_DT_leg` (growing.tex le:gr-loc, "divisor `±2iΩ`"): a matrix acting within the
polarization pairs by `c_k(s,s')` differs on leg `i` from a polarization-diagonal multiplier `σ`
by the diagonal error, `≤E‖Z‖²`, and the off-diagonal part, which pairs through `𝖩Z` with
multiplier `c_k(s,\bar s)/(i(λ_s-λ_{\bar s}))` (`pair_leg`). For the cut three-link return the
off-diagonal symbol is bounded by `\frac12TK^3`, `K=G/ν²` (`sym3_norm`), and the diagonal by
`cut3_diag` (`cut3_leg`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis FejerHolder
open scoped ComplexConjugate Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {ν : ℝ}

/-- The coefficient of a pair action on leg `i`. -/
theorem pair_coef {A : Matrix J J ℝ} {c : SlabGrid n M → Bool → Bool → ℂ}
    (hA : ActL pe A fun β β' => if β'.1=β.1 then c β.1 β.2 β'.2 else 0) {j : ℕ} (i : Fin j) (Z : Ten J j)
    (α : Fin j → SlabGrid n M × Bool) :
    tcoef pe (legOp A i Z) α=c (α i).1 (α i).2 (α i).2*tcoef pe Z α+
      c (α i).1 (α i).2 (!(α i).2)*tcoef pe Z (legFlip i α) := by
  rw [tcoef_act hA i Z α,Fintype.sum_prod_type,
    Finset.sum_eq_single (α i).1 (fun b _ hb => by simp [hb]) (by simp)]
  simp only [if_true,Fintype.sum_bool,legFlip,flipS]
  rcases h : α i with ⟨k,s⟩
  have hα : Function.update α i (k,s)=α := by rw [← h]; exact Function.update_eq_self i α
  cases s
  · simp only [hα,Bool.not_false]; ring
  · simp only [hα,Bool.not_true]

/-- **One leg: a pair action against a diagonal multiplier.** -/
theorem pair_leg (hν : 0<ν) {A B' : Matrix J J ℝ} {c : SlabGrid n M → Bool → Bool → ℂ}
    (hA : ActL pe A fun β β' => if β'.1=β.1 then c β.1 β.2 β'.2 else 0)
    {σ : SlabGrid n M × Bool → ℂ} (hB : LeftEig pe B' σ) {E G : ℝ}
    (hE : ∀ k s,‖c k s s-σ (k,s)‖ ≤ E) (hG0 : 0 ≤ G) (hG : ∀ k s,‖c k s (!s)‖ ≤ 2*ν*G)
    {j : ℕ} (i : Fin j) (Z : Ten J j) :
    |inner ℝ Z (legOp A i Z)-inner ℝ Z (legOp B' i Z)| ≤ E*‖Z‖^2+2*G*(‖cSum (perGen ν n M) Z‖*‖Z‖) := by
  set og : SlabGrid n M × Bool → ℂ := fun β => c β.1 β.2 (!β.2)/(Complex.I*(lam ν β-lam ν (flipS β):ℝ))
  have ogs : ∀ β,c β.1 β.2 (!β.2)=Complex.I*((lam ν β-lam ν (flipS β):ℝ):ℂ)*og β := by
    intro β
    have hW0 : 0<bareFrequency ν (gridPoint 0 β.1) := hν.trans_le (omega_ge hν _)
    have hne : Complex.I*((lam ν β-lam ν (flipS β):ℝ):ℂ) ≠ 0 := by
      rw [lam_flip]
      refine mul_ne_zero Complex.I_ne_zero ?_
      rw [Complex.ofReal_ne_zero]
      have : waveSign β.2 ≠ 0 := by cases β.2 <;> simp [waveSign]
      exact mul_ne_zero (mul_ne_zero two_ne_zero this) hW0.ne'
    simp only [og]; rw [mul_div_cancel₀ _ hne]
  have ogn : ∀ β,‖og β‖ ≤ G := by
    intro β
    have hW : ν ≤ bareFrequency ν (gridPoint 0 β.1) := omega_ge hν _
    have hW0 : 0<bareFrequency ν (gridPoint 0 β.1) := hν.trans_le hW
    have hd : ‖Complex.I*((lam ν β-lam ν (flipS β):ℝ):ℂ)‖=2*bareFrequency ν (gridPoint 0 β.1) := by
      rw [lam_flip,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      rcases β with ⟨k,s⟩
      cases s <;> simp [waveSign,abs_of_pos hW0]
    simp only [og]
    rw [norm_div,hd,div_le_iff₀ (by positivity)]
    have := hG β.1 β.2
    nlinarith
  set cz := tcoef pe Z
  set u := tcoef pe (cSum (perGen ν n M) Z)
  have hu : ∀ α,u α=(Complex.I*tLam ν α)*cz α := tcoef_J hν Z
  have hσ : ∀ α,legFlipE (n:=n) (M:=M) i α=legFlip i α := fun _ => rfl
  rw [tinner,tinner,← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have e : ∀ α,conj (cz α)*tcoef pe (legOp A i Z) α-conj (cz α)*tcoef pe (legOp B' i Z) α=
      conj (cz α)*(c (α i).1 (α i).2 (α i).2-σ (α i))*cz α+
      (-(conj (u α)*og (α i)*cz (legFlipE i α))-conj (cz α)*og (α i)*u (legFlipE i α)) := by
    intro α
    rw [pair_coef hA,tcoef_left hB,ogs (α i),hσ,hu,hu,tLam_flip]
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
    push_cast
    ring
  rw [← sum_sub_distrib,Finset.sum_congr rfl (fun α _ => e α)]
  simp only [sum_add_distrib,sum_sub_distrib,sum_neg_distrib]
  have d1 : ‖∑ α,conj (cz α)*(c (α i).1 (α i).2 (α i).2-σ (α i))*cz α‖ ≤ E*‖Z‖^2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [tparseval pe_orth pe_compl Z,mul_sum]
    refine sum_le_sum fun α _ => ?_
    rw [norm_mul,norm_mul,Complex.norm_conj]
    have := hE (α i).1 (α i).2
    calc ‖cz α‖*‖c (α i).1 (α i).2 (α i).2-σ (α i)‖*‖cz α‖
        =‖c (α i).1 (α i).2 (α i).2-σ ((α i).1,(α i).2)‖*‖cz α‖^2 := by ring
      _ ≤ E*‖cz α‖^2 := by gcongr
  have o1 := cs_perm (legFlipE i) u cz (fun α => og (α i)) hG0 (fun α => ogn (α i))
  have o2 := cs_perm (legFlipE i) cz u (fun α => og (α i)) hG0 (fun α => ogn (α i))
  rw [sqrt_coef,sqrt_coef] at o1 o2
  calc _ ≤ ‖∑ α,conj (cz α)*(c (α i).1 (α i).2 (α i).2-σ (α i))*cz α‖+
        (‖∑ α,conj (u α)*og (α i)*cz (legFlipE i α)‖+
          ‖∑ α,conj (cz α)*og (α i)*u (legFlipE i α)‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
    _ ≤ E*‖Z‖^2+(G*(‖cSum (perGen ν n M) Z‖*‖Z‖)+G*(‖Z‖*‖cSum (perGen ν n M) Z‖)) := by
        gcongr
    _ = _ := by ring

/-! ### The size of the cut three-link symbol -/

theorem triG_bound {μ : Fin 3 → SlabGrid n M × Bool → ℂ} {f : Fin 3 → PacketPoint → ℂ}
    (hμ : ∀ l z,gl ν (μ l) z=bareGridLine 0 (f l) z) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ l k,‖f l (0,k)‖ ≤ K)
    (k : SlabGrid n M) : ‖triG ν μ k‖ ≤ K^3 := by
  have sup : ∀ l z,‖bareGridLine (n:=n) (M:=M) 0 (f l) z‖ ≤ K := fun l z => by
    have h := (bare_grid_bounds (n:=n) (M:=M) (X:=0) hK (hb l)).1 (0,z)
    simpa [bareGridBoard] using h
  have mass : ∀ l,∑ z : I,‖bareGridLine (n:=n) (M:=M) 0 (f l) z‖^2 ≤ K^2 := fun l => by
    simpa [bareGridBoard] using bare_grid_mass (n:=n) (M:=M) (X:=0) (hb l) (0 : I)
  unfold triG
  refine (norm_sum_le _ _).trans ?_
  simp only [hμ,norm_mul]
  have u (z : I) : ‖slabChar k (-z)‖=1 := by simp [slabChar,faceCharacter,ZMod.stdAddChar_apply]
  calc ∑ z : I,‖slabChar k (-z)‖*(‖bareGridLine 0 (f 0) z‖*‖bareGridLine 0 (f 1) z‖*‖bareGridLine 0 (f 2) z‖)
      ≤ ∑ z : I,K*((‖bareGridLine 0 (f 0) z‖^2+‖bareGridLine 0 (f 1) z‖^2)/2) := by
        refine sum_le_sum fun z _ => ?_
        rw [u,one_mul]
        have a0 := norm_nonneg (bareGridLine (n:=n) (M:=M) 0 (f 0) z)
        have a1 := norm_nonneg (bareGridLine (n:=n) (M:=M) 0 (f 1) z)
        have s2 := sup 2 z
        have : ‖bareGridLine (n:=n) (M:=M) 0 (f 0) z‖*‖bareGridLine 0 (f 1) z‖ ≤
            (‖bareGridLine (n:=n) (M:=M) 0 (f 0) z‖^2+‖bareGridLine 0 (f 1) z‖^2)/2 := by
          nlinarith [sq_nonneg (‖bareGridLine (n:=n) (M:=M) 0 (f 0) z‖-‖bareGridLine 0 (f 1) z‖)]
        calc ‖bareGridLine (n:=n) (M:=M) 0 (f 0) z‖*‖bareGridLine 0 (f 1) z‖*‖bareGridLine 0 (f 2) z‖
            ≤ ((‖bareGridLine (n:=n) (M:=M) 0 (f 0) z‖^2+‖bareGridLine 0 (f 1) z‖^2)/2)*K :=
              mul_le_mul this s2 (norm_nonneg _) (by positivity)
          _ = _ := by ring
    _ = K*((∑ z : I,‖bareGridLine (n:=n) (M:=M) 0 (f 0) z‖^2+∑ z : I,‖bareGridLine 0 (f 1) z‖^2)/2) := by
        rw [← mul_sum,← sum_div,sum_add_distrib]
    _ ≤ K*((K^2+K^2)/2) := by gcongr <;> exact mass _
    _ = K^3 := by ring

theorem sym3_norm (p : 0<ν) {g : Fin 3 → Bool → SlabWave → ℂ} {G : ℝ} (hG : 0 ≤ G)
    (hgb : ∀ l b k,‖g l b k‖ ≤ G) {T : ℝ} (hT : 0 ≤ T) (k : SlabGrid n M) (s' : Bool) :
    ‖sym3 ν g T k s'‖ ≤ T*(G*(1/ν^2))^3 := by
  have bd : ∀ t ∈ Set.uIoc 0 T,‖triG ν (fun l => legMu ν (g l) t) k*
      Complex.exp (-(Complex.I*lam (n:=n) (M:=M) ν (k,s')*t))‖ ≤ (G*(1/ν^2))^3 := by
    intro t _
    rw [norm_mul,norm_lam_exp,mul_one]
    exact triG_bound (f:=fun l => wlk ν (g l) t) (fun l z => gl_leg (g l) t z) (by positivity)
      (fun l k => wlk_bound p (hgb l) t k) k
  have := intervalIntegral.norm_integral_le_of_norm_le_const bd
  rw [sub_zero,abs_of_nonneg hT] at this
  rw [sym3]; exact this.trans_eq (mul_comm _ _)

set_option maxHeartbeats 2000000 in
/-- **One leg: the cut three-link periodic return against `\frac16ρ^T(-k)`.** -/
theorem cut3_leg (p : 0<ν) {g : Fin 3 → Bool → SlabWave → ℝ} {G Lg : ℝ} (w : WtOK ν g G) (hLg : 0 ≤ Lg)
    (hL : ∀ l b x y,|g l b x-g l b y| ≤ Lg*(ch3 x y)^(1/4:ℝ)) (hg : ∀ l s k,g l (!s) (-k)=g l s k)
    {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M)
    (hρ : ∀ s k,(1/6)*retSym ν g T (!s) (-(-k))=conj ((1/6)*retSym ν g T s (-k)))
    {j : ℕ} (i : Fin j) (Z : Ten J j) :
    |inner ℝ Z (legOp (cut3 (n:=n) (M:=M) ν (fun l b => rcw (g l b)) T) i Z)-
        inner ℝ Z (legOp (polMat (sampleC (n:=n) (M:=M) fun s k => (1/6)*retSym ν g T s (-k))) i Z)| ≤
      (1/2)*(T*rate3 ν G Lg T N)*‖Z‖^2+2*(T*(G*(1/ν^2))^3/(4*ν))*(‖cSum (perGen ν n M) Z‖*‖Z‖) := by
  have hG := w.nonneg
  have hgc : ∀ l s k,rcw (g l (!s)) (-k)=conj (rcw (g l s) k) := fun l s k => by
    simp only [rcw,Complex.conj_ofReal,hg]
  have hA := cut3_act (n:=n) (M:=M) (g:=fun l b => rcw (g l b)) p hgc T
  have hB := polMat_left (n:=n) (M:=M) (sampleC_flip (ρ:=fun s k => (1/6)*retSym ν g T s (-k)) fun s k => by
    simpa using hρ s k)
  refine pair_leg (c:=fun k s s' => conj (energyPolar s true)*energyPolar s' true*
    sym3 ν (fun l b => rcw (g l b)) T k s') p hA hB (fun k s => ?_) (by positivity) (fun k s => ?_) i Z
  · simpa [sampleC] using cut3_diag p w hLg hL hT hn hM k s
  · rw [norm_mul,norm_mul,Complex.norm_conj]
    have h1 : ‖energyPolar s true‖*‖energyPolar (!s) true‖=1/2 := by
      rw [← Complex.norm_conj (energyPolar s true),← norm_mul,polar_tt]
      cases s <;> norm_num [waveSign]
    rw [h1]
    have := sym3_norm p hG (fun l b => rcw_bound (w.bound l b)) hT k (!s)
    have hν : (0:ℝ)<ν := p
    rw [show 2*ν*(T*(G*(1/ν^2))^3/(4*ν))=T*(G*(1/ν^2))^3/2 by field_simp; ring]
    linarith

end
end SlabHeat3D
