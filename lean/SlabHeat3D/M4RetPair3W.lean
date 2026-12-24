import SlabHeat3D.M4RetFlip3

/-!
# M4, le:dir-return: the bilinear one-leg comparison

(P2): "off-diagonal polarization terms are removed by the commutator argument of
Lemma le:gr-loc, also in the presence of a fixed diagonal weight on another leg". With a frozen
position factor in front of the marked leg the pairing is `⟨W,A_iZ⟩` with `W=Φ_iZ`; the
diagonal error is `E‖W‖‖Z‖` and the off-diagonal part pairs through `𝖩W` and `𝖩Z`
(`pair_bil`, `cut3_bil`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis FejerHolder
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {ν : ℝ}

/-- **One leg, bilinear: a pair action against a diagonal multiplier.** -/
theorem pair_bil (hν : 0<ν) {A B' : Matrix J J ℝ} {c : SlabGrid n M → Bool → Bool → ℂ}
    (hA : ActL pe A fun β β' => if β'.1=β.1 then c β.1 β.2 β'.2 else 0)
    {σ : SlabGrid n M × Bool → ℂ} (hB : LeftEig pe B' σ) {E G : ℝ}
    (hE : ∀ k s,‖c k s s-σ (k,s)‖ ≤ E) (hG0 : 0 ≤ G) (hG : ∀ k s,‖c k s (!s)‖ ≤ 2*ν*G)
    {j : ℕ} (i : Fin j) (W Z : Ten J j) :
    |inner ℝ W (legOp A i Z)-inner ℝ W (legOp B' i Z)| ≤
      E*(‖W‖*‖Z‖)+G*(‖cSum (perGen ν n M) W‖*‖Z‖+‖W‖*‖cSum (perGen ν n M) Z‖) := by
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
  set cw := tcoef pe W
  set cz := tcoef pe Z
  set uw := tcoef pe (cSum (perGen ν n M) W)
  set uz := tcoef pe (cSum (perGen ν n M) Z)
  have hw : ∀ α,uw α=(Complex.I*tLam ν α)*cw α := tcoef_J hν W
  have hz : ∀ α,uz α=(Complex.I*tLam ν α)*cz α := tcoef_J hν Z
  have hσ : ∀ α,legFlipE (n:=n) (M:=M) i α=legFlip i α := fun _ => rfl
  rw [tinner,tinner,← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have e : ∀ α,conj (cw α)*tcoef pe (legOp A i Z) α-conj (cw α)*tcoef pe (legOp B' i Z) α=
      conj (cw α)*(c (α i).1 (α i).2 (α i).2-σ (α i))*cz α+
      (-(conj (uw α)*og (α i)*cz (legFlipE i α))-conj (cw α)*og (α i)*uz (legFlipE i α)) := by
    intro α
    rw [pair_coef hA,tcoef_left hB,ogs (α i),hσ,hw,hz,tLam_flip]
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
    push_cast
    ring
  rw [← sum_sub_distrib,Finset.sum_congr rfl (fun α _ => e α)]
  simp only [sum_add_distrib,sum_sub_distrib,sum_neg_distrib]
  have hEp : 0 ≤ E := (norm_nonneg _).trans (hE 0 true)
  have d1 : ‖∑ α,conj (cw α)*(c (α i).1 (α i).2 (α i).2-σ (α i))*cz α‖ ≤ E*(‖W‖*‖Z‖) := by
    have := cs_perm (Equiv.refl _) cw cz (fun α => c (α i).1 (α i).2 (α i).2-σ (α i)) hEp
      (fun α => by simpa using hE (α i).1 (α i).2)
    rw [sqrt_coef,sqrt_coef] at this
    simpa using this
  have o1 := cs_perm (legFlipE i) uw cz (fun α => og (α i)) hG0 (fun α => ogn (α i))
  have o2 := cs_perm (legFlipE i) cw uz (fun α => og (α i)) hG0 (fun α => ogn (α i))
  rw [sqrt_coef,sqrt_coef] at o1 o2
  calc _ ≤ ‖∑ α,conj (cw α)*(c (α i).1 (α i).2 (α i).2-σ (α i))*cz α‖+
        (‖∑ α,conj (uw α)*og (α i)*cz (legFlipE i α)‖+
          ‖∑ α,conj (cw α)*og (α i)*uz (legFlipE i α)‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
    _ ≤ E*(‖W‖*‖Z‖)+(G*(‖cSum (perGen ν n M) W‖*‖Z‖)+G*(‖W‖*‖cSum (perGen ν n M) Z‖)) := by
        gcongr
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- **One leg, bilinear: the cut three-link periodic return against `\frac16ρ^T(-k)`.** -/
theorem cut3_bil (p : 0<ν) {g : Fin 3 → Bool → SlabWave → ℝ} {G Lg : ℝ} (w : WtOK ν g G) (hLg : 0 ≤ Lg)
    (hL : ∀ l b x y,|g l b x-g l b y| ≤ Lg*(ch3 x y)^(1/4:ℝ)) (hg : ∀ l s k,g l (!s) (-k)=g l s k)
    {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M) {j : ℕ} (i : Fin j) (W Z : Ten J j) :
    |inner ℝ W (legOp (cut3 (n:=n) (M:=M) ν (fun l b => rcw (g l b)) T) i Z)-
        inner ℝ W (legOp (polMat (sampleC (n:=n) (M:=M) fun s k => (1/6)*retSym ν g T s (-k))) i Z)| ≤
      (1/2)*(T*rate3 ν G Lg T N)*(‖W‖*‖Z‖)+
        T*(G*(1/ν^2))^3/(4*ν)*(‖cSum (perGen ν n M) W‖*‖Z‖+‖W‖*‖cSum (perGen ν n M) Z‖) := by
  have hG := w.nonneg
  have hgc : ∀ l s k,rcw (g l (!s)) (-k)=conj (rcw (g l s) k) := fun l s k => by
    simp only [rcw,Complex.conj_ofReal,hg]
  have hA := cut3_act (n:=n) (M:=M) (g:=fun l b => rcw (g l b)) p hgc T
  have hρ : ∀ s k,(1/6)*retSym ν g T (!s) (-(-k))=conj ((1/6)*retSym ν g T s (-k)) := fun s k => by
    rw [EulerSum.retSym_flip hg T s (-(-k)),neg_neg,map_mul]
    congr 1
    rw [show (1/6:ℂ)=((1/6:ℝ):ℂ) by push_cast; ring,Complex.conj_ofReal]
  have hB := polMat_left (n:=n) (M:=M) (sampleC_flip (ρ:=fun s k => (1/6)*retSym ν g T s (-k)) fun s k => by
    simpa using hρ s k)
  refine pair_bil (c:=fun k s s' => conj (energyPolar s true)*energyPolar s' true*
    sym3 ν (fun l b => rcw (g l b)) T k s') p hA hB (fun k s => ?_) (by positivity) (fun k s => ?_) i W Z
  · simpa [sampleC] using cut3_diag p w hLg hL hT hn hM k s
  · rw [norm_mul,norm_mul,Complex.norm_conj]
    have h1 : ‖energyPolar s true‖*‖energyPolar (!s) true‖=1/2 := by
      rw [← Complex.norm_conj (energyPolar s true),← norm_mul,polar_tt]
      cases s <;> norm_num [waveSign]
    rw [h1]
    have := sym3_norm p hG (fun l b => rcw_bound (w.bound l b)) hT k (!s)
    rw [show 2*ν*(T*(G*(1/ν^2))^3/(4*ν))=T*(G*(1/ν^2))^3/2 by field_simp; ring]
    linarith

end
end SlabHeat3D
