import SlabHeat3D.M4ModeForward

/-!
# M4: one transverse mode away from resonance (le:dir-face, third line)

directional.tex, proof of le:dir-face: "Otherwise the interior matrix is at distance at least
`δ/2` from zero and the face momenta serve as Dirichlet data."

The interior matrix is `λ-T`, `(Tq)_l=q_{l+1}+q_{l-1}` with Dirichlet zeros. Since `⟨q,Tq⟩` is real
and at most `2‖q‖²` in size, `|⟨q,(λ-T)q⟩|≥dist(λ,[-2,2])‖q‖²`; hence `‖(λ-T)q‖≥δ‖q‖`. A depth
weight `w_l=e^{-b·depth l}` with `e^b-1` small changes `T` by a small amount, so the same bound
holds for `wp`, with the face values as data.
-/

namespace SlabHeat3D
open Finset

noncomputable section

/-- **The interior Jacobi lower bound.** If `q_0=0` and `q_l=0` for `l≥N`, and `λ` is at distance
`≥δ` from `[-2,2]`, then `δ²∑|q_l|²≤∑_{interior}|λq_l-q_{l+1}-q_{l-1}|²`. -/
theorem jacobi_lower {N : ℕ} {lam : ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ x : ℝ,|x| ≤ 2 → δ ≤ ‖lam-x‖)
    (q : ℕ → ℂ) (h0 : q 0=0) (hN : ∀ l,N ≤ l → q l=0) :
    δ^2*∑ l ∈ range (N+1),‖q l‖^2 ≤
      ∑ l ∈ range (N+1),(if 1 ≤ l ∧ l+1 ≤ N then ‖lam*q l-q (l+1)-q (l-1)‖^2 else 0) := by
  set Q := ∑ l ∈ range (N+1),‖q l‖^2
  set u : ℕ → ℂ := fun l => lam*q l-q (l+1)-q (l-1)
  have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  -- the support of `q`
  have hsupp : ∀ l,¬(1 ≤ l ∧ l+1 ≤ N) → q l=0 := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with h | h
    · rw [h,h0]
    · exact hN l (by omega)
  set A : ℂ := ∑ l ∈ range (N+1),(starRingEnd ℂ) (q l)*q (l+1)
  have hA' : ∑ l ∈ range (N+1),(starRingEnd ℂ) (q l)*q (l-1)=(starRingEnd ℂ) A := by
    rw [sum_range_succ']
    simp only [h0,map_zero,zero_mul,add_zero,Nat.add_sub_cancel]
    simp only [A,map_sum,map_mul,Complex.conj_conj]
    rw [sum_range_succ,hN N le_rfl]
    simp only [map_zero,zero_mul,add_zero,mul_comm]
  have hS : ∑ l ∈ range (N+1),(starRingEnd ℂ) (q l)*u l=lam*Q-(2*A.re:ℝ) := by
    simp only [u,mul_sub,sum_sub_distrib,hA']
    have e1 : ∑ l ∈ range (N+1),(starRingEnd ℂ) (q l)*(lam*q l)=lam*Q := by
      simp only [Q,Complex.ofReal_sum,mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [Complex.ofReal_pow,← Complex.conj_mul']; ring
    rw [e1]
    have : A+(starRingEnd ℂ) A=((2*A.re:ℝ):ℂ) := by
      rw [Complex.add_conj]
    rw [← this]; ring
  -- `|A|≤Q`
  have hshift : ∑ l ∈ range (N+1),‖q (l+1)‖^2 ≤ Q := by
    have : ∑ l ∈ range (N+1),‖q (l+1)‖^2+‖q 0‖^2=Q+‖q (N+1)‖^2 := by
      rw [← sum_range_succ' (fun l => ‖q l‖^2) (N+1),sum_range_succ]
    rw [h0,hN (N+1) (by omega)] at this; simp at this; linarith
  have hAQ : |A.re| ≤ Q := by
    refine (Complex.abs_re_le_norm A).trans ((norm_sum_le _ _).trans ?_)
    calc ∑ l ∈ range (N+1),‖(starRingEnd ℂ) (q l)*q (l+1)‖
        ≤ ∑ l ∈ range (N+1),(‖q l‖^2+‖q (l+1)‖^2)/2 := by
          refine sum_le_sum fun l _ => ?_
          rw [norm_mul,Complex.norm_conj]
          nlinarith [sq_nonneg (‖q l‖-‖q (l+1)‖)]
      _ ≤ Q := by rw [← sum_div,sum_add_distrib]; linarith
  -- Cauchy–Schwarz on the support
  set U := ∑ l ∈ range (N+1),(if 1 ≤ l ∧ l+1 ≤ N then ‖u l‖^2 else 0)
  have hCS : (∑ l ∈ range (N+1),‖q l‖*‖u l‖)^2 ≤ Q*U := by
    have e : ∑ l ∈ range (N+1),‖q l‖*‖u l‖=
        ∑ l ∈ range (N+1),‖q l‖*(if 1 ≤ l ∧ l+1 ≤ N then ‖u l‖ else 0) := by
      refine sum_congr rfl fun l _ => ?_
      by_cases h : 1 ≤ l ∧ l+1 ≤ N
      · rw [if_pos h]
      · rw [if_neg h,hsupp l h]; simp
    rw [e]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
    congr 1; refine sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  have hlow : δ*Q ≤ ∑ l ∈ range (N+1),‖q l‖*‖u l‖ := by
    have hn : ‖lam*Q-(2*A.re:ℝ)‖ ≤ ∑ l ∈ range (N+1),‖q l‖*‖u l‖ := by
      rw [← hS]; refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine sum_congr rfl fun l _ => ?_; rw [norm_mul,Complex.norm_conj]
    rcases hQ0.lt_or_eq with hQ | hQ
    · have hx : |2*A.re/Q| ≤ 2 := by
        rw [abs_div,abs_of_pos hQ,div_le_iff₀ hQ,abs_mul]; norm_num; linarith
      have := hd _ hx
      have e : lam*Q-(2*A.re:ℝ)=(Q:ℂ)*(lam-((2*A.re/Q:ℝ):ℂ)) := by
        have : (Q:ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
        push_cast; field_simp
      rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hQ] at hn
      nlinarith
    · rw [← hQ]; simp only [mul_zero]; exact sum_nonneg fun _ _ => by positivity
  rcases hQ0.lt_or_eq with hQ | hQ
  · have h1 : (δ*Q)^2 ≤ Q*U := (pow_le_pow_left₀ (by positivity) hlow 2).trans hCS
    have : δ^2*Q*Q ≤ U*Q := by nlinarith
    exact le_of_mul_le_mul_right this hQ
  · rw [← hQ,mul_zero]; exact sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- The depth of layer `l` of `0..N`, counted from the nearest face. -/
def mdepth (N l : ℕ) : ℕ := min l (N-l)

/-- The depth weight `e^{-b·depth}`. -/
def mwt (b : ℝ) (N l : ℕ) : ℝ := Real.exp (-b*(mdepth N l:ℝ))

theorem mwt_pos (b : ℝ) (N l : ℕ) : 0<mwt b N l := Real.exp_pos _

theorem mwt_le_one {b : ℝ} (hb : 0 ≤ b) (N l : ℕ) : mwt b N l ≤ 1 :=
  Real.exp_le_one_iff.mpr (by have : (0:ℝ) ≤ mdepth N l := Nat.cast_nonneg _; nlinarith)

theorem mdepth_step (N l : ℕ) : |(mdepth N l:ℝ)-mdepth N (l+1)| ≤ 1 := by
  have h1 : mdepth N l ≤ mdepth N (l+1)+1 := by unfold mdepth; omega
  have h2 : mdepth N (l+1) ≤ mdepth N l+1 := by unfold mdepth; omega
  have h1' : (mdepth N l:ℝ) ≤ mdepth N (l+1)+1 := by exact_mod_cast h1
  have h2' : (mdepth N (l+1):ℝ) ≤ mdepth N l+1 := by exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith

/-- `|e^{-bx}-e^{-by}|≤(e^b-1)e^{-by}` when `|x-y|≤1`. -/
theorem exp_diff_le {b x y : ℝ} (hb : 0 ≤ b) (hxy : |x-y| ≤ 1) :
    |Real.exp (-b*x)-Real.exp (-b*y)| ≤ (Real.exp b-1)*Real.exp (-b*y) := by
  have e : Real.exp (-b*x)=Real.exp (-b*y)*Real.exp (-b*(x-y)) := by rw [← Real.exp_add]; ring_nf
  rw [e,← mul_sub_one,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have ht : |-b*(x-y)| ≤ b := by rw [abs_mul,abs_neg,abs_of_nonneg hb]; nlinarith [abs_nonneg (x-y)]
  rcases le_total 0 (-b*(x-y)) with h | h
  · rw [abs_of_nonneg (by linarith [Real.add_one_le_exp (-b*(x-y))])]
    have := Real.exp_le_exp.mpr ((le_abs_self _).trans ht); linarith
  · rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h])]
    have h1 : Real.exp (-b) ≤ Real.exp (-b*(x-y)) := Real.exp_le_exp.mpr (by linarith [neg_abs_le (-b*(x-y))])
    have h2 : Real.exp b*Real.exp (-b)=1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos b,Real.exp_pos (-b),sq_nonneg (Real.exp b-1)]

theorem mwt_step {b : ℝ} (hb : 0 ≤ b) (N l : ℕ) :
    |mwt b N l-mwt b N (l+1)| ≤ (Real.exp b-1)*mwt b N (l+1) :=
  exp_diff_le hb (mdepth_step N l)

theorem mwt_step' {b : ℝ} (hb : 0 ≤ b) (N l : ℕ) :
    |mwt b N (l+1)-mwt b N l| ≤ (Real.exp b-1)*mwt b N l :=
  exp_diff_le hb (by rw [abs_sub_comm]; exact mdepth_step N l)

theorem shift_up_le {N : ℕ} (q : ℕ → ℂ) (h : ∀ l,N ≤ l → q l=0) :
    ∑ l ∈ range (N+1),‖q (l+1)‖^2 ≤ ∑ l ∈ range (N+1),‖q l‖^2 := by
  have : ∑ l ∈ range (N+1),‖q (l+1)‖^2+‖q 0‖^2=∑ l ∈ range (N+1),‖q l‖^2+‖q (N+1)‖^2 := by
    rw [← sum_range_succ' (fun l => ‖q l‖^2) (N+1),sum_range_succ]
  rw [h (N+1) (by omega),norm_zero] at this; nlinarith [sq_nonneg ‖q 0‖]

theorem shift_down_le {N : ℕ} (q : ℕ → ℂ) (h0 : q 0=0) :
    ∑ l ∈ range (N+1),‖q (l-1)‖^2 ≤ ∑ l ∈ range (N+1),‖q l‖^2 := by
  rw [sum_range_succ',sum_range_succ]
  simp only [Nat.add_sub_cancel,Nat.zero_sub,h0,norm_zero]
  nlinarith [sq_nonneg ‖q N‖]

theorem sum_ite_single_le {N : ℕ} (P : ℕ → Prop) [DecidablePred P] (hP : ∀ a b,P a → P b → a=b) (x : ℝ) :
    ∑ l ∈ range (N+1),(if P l then x else 0)^2 ≤ x^2 := by
  have e : ∑ l ∈ range (N+1),(if P l then x else 0)^2=((range (N+1)).filter P).card*x^2 := by
    rw [card_eq_sum_ones,Nat.cast_sum,sum_mul,sum_filter]
    refine sum_congr rfl fun l _ => ?_; split_ifs <;> simp
  rw [e]
  have : ((range (N+1)).filter P).card ≤ 1 :=
    card_le_one.mpr fun a ha b hb => hP a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have : (((range (N+1)).filter P).card:ℝ) ≤ 1 := by exact_mod_cast this
  nlinarith [sq_nonneg x]

/-- **One transverse mode away from resonance.** If `λ` is at distance `≥δ` from `[-2,2]`, the
interior recursion `λp_l=p_{l+1}+p_{l-1}-e_lp_l+r_l` (`1≤l≤N-1`) with `|e_l|≤η`, and the weight
`w=e^{-b·depth}` satisfies `6(2(e^b-1)²+η²)≤δ²/2`, then
`δ²∑w²|p|²≤12∑w²|r|²+(12+δ²)(|p_0|²+|p_N|²)`. -/
theorem mode_nonres {N : ℕ} {lam : ℂ} {δ η b : ℝ} (hδ : 0 ≤ δ) (hd : ∀ x : ℝ,|x| ≤ 2 → δ ≤ ‖lam-x‖)
    (hb : 0 ≤ b) (hη : 0 ≤ η) (hsm : 6*(2*(Real.exp b-1)^2+η^2) ≤ δ^2/2) (p e r : ℕ → ℂ)
    (he : ∀ l,‖e l‖ ≤ η) (hrec : ∀ l,1 ≤ l → l+1 ≤ N → lam*p l=p (l+1)+p (l-1)-e l*p l+r l) :
    δ^2*∑ l ∈ range (N+1),mwt b N l^2*‖p l‖^2 ≤
      12*∑ l ∈ range (N+1),mwt b N l^2*‖r l‖^2+(12+δ^2)*(‖p 0‖^2+‖p N‖^2) := by
  set w := mwt b N
  have hw0 (l : ℕ) : 0 ≤ w l := (mwt_pos b N l).le
  have hw1 (l : ℕ) : w l ≤ 1 := mwt_le_one hb N l
  have heb : 0 ≤ Real.exp b-1 := by linarith [Real.one_le_exp hb]
  set q : ℕ → ℂ := fun l => if 1 ≤ l ∧ l+1 ≤ N then (w l:ℂ)*p l else 0
  have q0 : q 0=0 := by simp [q]
  have qN : ∀ l,N ≤ l → q l=0 := fun l hl => by simp only [q]; rw [if_neg (by omega)]
  have qint : ∀ l,1 ≤ l → l+1 ≤ N → q l=(w l:ℂ)*p l := fun l h1 h2 => by simp only [q]; rw [if_pos ⟨h1,h2⟩]
  have nwr (l : ℕ) (z : ℂ) : ‖(w l:ℂ)*z‖=w l*‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw0 l)]
  set Q := ∑ l ∈ range (N+1),‖q l‖^2
  set u : ℕ → ℂ := fun l => lam*q l-q (l+1)-q (l-1)
  have hlow := jacobi_lower hδ hd q q0 qN
  -- the pointwise bound on the interior
  have hpt : ∀ l,1 ≤ l → l+1 ≤ N → ‖u l‖ ≤ (Real.exp b-1)*‖q (l+1)‖+(if l+1=N then ‖p N‖ else 0)+
      ((Real.exp b-1)*‖q (l-1)‖+(if l=1 then ‖p 0‖ else 0))+η*‖q l‖+w l*‖r l‖ := by
    intro l h1 h2
    have eu : u l=((w l:ℂ)*p (l+1)-q (l+1))+((w l:ℂ)*p (l-1)-q (l-1))-e l*q l+(w l:ℂ)*r l := by
      simp only [u]; rw [qint l h1 h2]
      linear_combination (w l:ℂ)*hrec l h1 h2
    rw [eu]
    have T1 : ‖(w l:ℂ)*p (l+1)-q (l+1)‖ ≤ (Real.exp b-1)*‖q (l+1)‖+(if l+1=N then ‖p N‖ else 0) := by
      by_cases hl : l+1=N
      · rw [if_pos hl,qN (l+1) hl.ge,sub_zero,nwr,← hl]
        have := mul_le_of_le_one_left (norm_nonneg (p (l+1))) (hw1 l)
        rw [norm_zero,mul_zero,zero_add]; exact this
      · rw [if_neg hl,qint (l+1) (by omega) (by omega),← sub_mul,norm_mul,← Complex.ofReal_sub,
          Complex.norm_real,Real.norm_eq_abs,add_zero,nwr,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mwt_step hb N l) (norm_nonneg _)
    have T2 : ‖(w l:ℂ)*p (l-1)-q (l-1)‖ ≤ (Real.exp b-1)*‖q (l-1)‖+(if l=1 then ‖p 0‖ else 0) := by
      by_cases hl : l=1
      · subst hl; rw [if_pos rfl]; simp only [Nat.sub_self,q0,sub_zero,norm_zero,mul_zero,zero_add]
        rw [nwr]; exact mul_le_of_le_one_left (norm_nonneg _) (hw1 1)
      · obtain ⟨k,rfl⟩ : ∃ k,l=k+1 := ⟨l-1,by omega⟩
        rw [if_neg hl,Nat.add_sub_cancel,qint k (by omega) (by omega),← sub_mul,norm_mul,
          ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,add_zero,nwr,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mwt_step' hb N k) (norm_nonneg _)
    have T3 : ‖e l*q l‖ ≤ η*‖q l‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (he l) (norm_nonneg _)
    calc _ ≤ ‖(w l:ℂ)*p (l+1)-q (l+1)‖+‖(w l:ℂ)*p (l-1)-q (l-1)‖+‖e l*q l‖+‖(w l:ℂ)*r l‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ _ := by rw [nwr]; linarith
  set c := Real.exp b-1
  set Rr := ∑ l ∈ range (N+1),w l^2*‖r l‖^2
  have six (a1 a2 a3 a4 a5 a6 : ℝ) : (a1+a2+a3+a4+a5+a6)^2 ≤ 6*(a1^2+a2^2+a3^2+a4^2+a5^2+a6^2) := by
    nlinarith [sq_nonneg (a1-a2),sq_nonneg (a1-a3),sq_nonneg (a1-a4),sq_nonneg (a1-a5),sq_nonneg (a1-a6),
      sq_nonneg (a2-a3),sq_nonneg (a2-a4),sq_nonneg (a2-a5),sq_nonneg (a2-a6),sq_nonneg (a3-a4),
      sq_nonneg (a3-a5),sq_nonneg (a3-a6),sq_nonneg (a4-a5),sq_nonneg (a4-a6),sq_nonneg (a5-a6)]
  have hU : ∑ l ∈ range (N+1),(if 1 ≤ l ∧ l+1 ≤ N then ‖u l‖^2 else 0) ≤
      6*(c^2*∑ l ∈ range (N+1),‖q (l+1)‖^2+∑ l ∈ range (N+1),(if l+1=N then ‖p N‖ else 0)^2+
        c^2*∑ l ∈ range (N+1),‖q (l-1)‖^2+∑ l ∈ range (N+1),(if l=1 then ‖p 0‖ else 0)^2+η^2*Q+Rr) := by
    simp only [mul_sum,← sum_add_distrib,Q,Rr]
    refine sum_le_sum fun l _ => ?_
    by_cases h : 1 ≤ l ∧ l+1 ≤ N
    · rw [if_pos h]
      set B := (if l+1=N then ‖p N‖ else 0)
      set D := (if l=1 then ‖p 0‖ else 0)
      have h1 := hpt l h.1 h.2
      have h2 : ‖u l‖^2 ≤ (c*‖q (l+1)‖+B+c*‖q (l-1)‖+D+η*‖q l‖+w l*‖r l‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
      refine h2.trans ((six _ _ _ _ _ _).trans (le_of_eq ?_)); simp only [mul_pow]
    · rw [if_neg h]; positivity
  have hq1 := shift_up_le q qN
  have hq2 := shift_down_le (N:=N) q q0
  have hs1 := sum_ite_single_le (N:=N) (fun l => l+1=N) (fun a b ha hb => by simp only at ha hb; omega) ‖p N‖
  have hs2 := sum_ite_single_le (N:=N) (fun l => l=1) (fun a b ha hb => by simp only at ha hb; omega) ‖p 0‖
  have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have hc2 : 0 ≤ c^2 := sq_nonneg _
  have hmain : δ^2*Q ≤ 12*(Rr+‖p 0‖^2+‖p N‖^2) := by
    have h0 := hlow.trans hU
    have h1 := mul_le_mul_of_nonneg_left hq1 hc2
    have h2 := mul_le_mul_of_nonneg_left hq2 hc2
    have h3 := mul_le_mul_of_nonneg_right hsm hQ0
    have h4 : 6*(2*c^2+η^2)*Q=6*(c^2*Q+c^2*Q+η^2*Q) := by ring
    linarith
  have hfin : ∑ l ∈ range (N+1),w l^2*‖p l‖^2 ≤ Q+‖p 0‖^2+‖p N‖^2 := by
    have e0 : ∑ l ∈ range (N+1),(if l=0 then ‖p 0‖^2 else 0)=‖p 0‖^2 := by
      rw [sum_ite_eq']; simp
    have eN : ∑ l ∈ range (N+1),(if l=N then ‖p N‖^2 else 0)=‖p N‖^2 := by
      rw [sum_ite_eq']; simp
    rw [← e0,← eN,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun l hl => ?_
    have hlN := mem_range.mp hl
    by_cases h : 1 ≤ l ∧ l+1 ≤ N
    · rw [qint l h.1 h.2,nwr,mul_pow,if_neg (by omega),if_neg (by omega)]; simp
    · have hq : q l=0 := by simp only [q]; rw [if_neg h]
      rw [hq,norm_zero]
      have hw2 : w l^2 ≤ 1 := by nlinarith [hw0 l,hw1 l]
      rcases Nat.eq_zero_or_pos l with h0 | h0
      · subst h0; rw [if_pos rfl]
        have := mul_le_of_le_one_left (sq_nonneg ‖p 0‖) hw2
        split_ifs <;> nlinarith [sq_nonneg ‖p N‖]
      · have : l=N := by omega
        subst this; rw [if_pos rfl,if_neg (by omega)]
        have := mul_le_of_le_one_left (sq_nonneg ‖p l‖) hw2
        nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hfin (sq_nonneg δ)]

end
end SlabHeat3D
