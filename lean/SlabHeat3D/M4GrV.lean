import SlabHeat3D.M4Tensor
import SlabHeat3D.M4Energy
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# M4: Lemma le:gr-V, the pair operators `𝖣_{rl}`

Paper, propagator.tex, before Lemma le:graded: "For two marked legs `r,l`
let `𝖣_{rl}` act on these legs by `∑_i(a_i⊗a_i)(a_i⊗a_i)^T`", with
`a_i=D_H^{-1}P_q^Te_i` the position reading at site `i` in energy
coordinates. Proof of le:gr-V: "Each reading has operator norm at most one,
since a row tensor product is a restriction of a tensor product".

Here `𝖣_{rl}=∑_i(Q_i)_r(Q_i)_l` with `Q_i=a_ia_i^T`. Assuming
`∑_ia_ia_i^T≤I` (the readings `a_i^Tx=q_i` satisfy `∑_iq_i²≤|x|²`) we show
`0≤⟨𝖣_{rl}K,K⟩≤‖K‖²`, that `𝖣_{rl}` is symmetric, and `‖𝖣_{rl}K‖≤‖K‖`.
-/

namespace SlabHeat3D.Tensor
open Function Finset

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- `Q=vv^T`. -/
def qm (v : J → ℝ) : Matrix J J ℝ := fun c s => v c*v s

/-- A row matrix with `S^TS=vv^T`. -/
def sm (c0 : J) (v : J → ℝ) : Matrix J J ℝ := fun c s => if c=c0 then v s else 0

theorem sm_tt (c0 : J) (v : J → ℝ) : (sm c0 v).transpose*sm c0 v=qm v := by
  ext c s; simp [sm,qm,Matrix.mul_apply]

theorem qm_transpose (v : J → ℝ) : (qm v).transpose=qm v := by
  ext c s; simp [qm,mul_comm]

/-- A symmetric operator on tensors obeying a quadratic-form bound. -/
theorem qm_form (v w : J → ℝ) : ∑ c,∑ s,w c*qm v c s*w s=(∑ c,v c*w c)^2 := by
  simp only [qm,sq,sum_mul,mul_sum]
  exact sum_congr rfl fun c _ => sum_congr rfl fun s _ => by ring

/-- `⟨(Q)_rK,K⟩=‖(S)_rK‖²`. -/
theorem inner_qm_eq (c0 : J) (v : J → ℝ) (r : Fin j) (K : Ten J j) :
    ⟪legOp (qm v) r K, K⟫=‖legOp (sm c0 v) r K‖^2 := by
  rw [← sm_tt c0 v,← legOp_mul,ContinuousLinearMap.comp_apply,inner_legOp,Matrix.transpose_transpose,
    real_inner_self_eq_norm_sq]

/-- `‖(S)_rK‖²≤|v|²‖K‖²`. -/
theorem norm_sm_le (c0 : J) (v : J → ℝ) (r : Fin j) (K : Ten J j) :
    ‖legOp (sm c0 v) r K‖^2 ≤ (∑ c,v c^2)*‖K‖^2 := by
  rw [← inner_qm_eq c0]
  refine inner_legOp_le _ r (fun w => ?_) K
  rw [qm_form]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

variable {I : Type*} [Fintype I] (a : I → J → ℝ)

/-- **`𝖣_{rl}=∑_i(a_ia_i^T)_r(a_ia_i^T)_l`.** -/
noncomputable def pairD (r l : Fin j) : Ten J j →L[ℝ] Ten J j :=
  ∑ i,(legOp (qm (a i)) r).comp (legOp (qm (a i)) l)

theorem pairD_term (c0 : J) (v : J → ℝ) {r l : Fin j} (h : r ≠ l) (K : Ten J j) :
    ⟪legOp (qm v) r (legOp (qm v) l K), K⟫=‖legOp (sm c0 v) r (legOp (sm c0 v) l K)‖^2 := by
  rw [← sm_tt c0 v,← legOp_mul,← legOp_mul]
  simp only [ContinuousLinearMap.comp_apply]
  rw [inner_legOp,Matrix.transpose_transpose]
  -- move `(Sᵀ)_l` across `S_r`
  have hc := congrArg (fun T => T (legOp (sm c0 v) l K)) (legOp_comm (sm c0 v) (sm c0 v).transpose h)
  simp only [ContinuousLinearMap.comp_apply] at hc
  rw [hc,inner_legOp,Matrix.transpose_transpose]
  have hc2 := congrArg (fun T => T K) (legOp_comm (sm c0 v) (sm c0 v) h)
  simp only [ContinuousLinearMap.comp_apply] at hc2
  rw [← hc2,real_inner_self_eq_norm_sq]

theorem pairD_nonneg (c0 : J) {r l : Fin j} (h : r ≠ l) (K : Ten J j) : 0 ≤ ⟪pairD a r l K, K⟫ := by
  simp only [pairD,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,sum_inner]
  exact sum_nonneg fun i _ => by rw [pairD_term c0 (a i) h]; positivity

/-- **`⟨𝖣_{rl}K,K⟩≤‖K‖²`** if `∑_i(a_i·w)²≤|w|²`. -/
theorem pairD_le (c0 : J) (ha : ∀ w : J → ℝ,∑ i,(∑ c,a i c*w c)^2 ≤ ∑ c,w c^2) {r l : Fin j} (h : r ≠ l)
    (K : Ten J j) : ⟪pairD a r l K, K⟫ ≤ ‖K‖^2 := by
  have hai : ∀ i,∑ c,a i c^2 ≤ 1 := by
    intro i
    have h1 := ha (a i)
    have h2 : (∑ c,a i c*a i c)^2 ≤ ∑ i',(∑ c,a i' c*a i c)^2 :=
      single_le_sum (f:=fun i' => (∑ c,a i' c*a i c)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have e : ∑ c,a i c*a i c=∑ c,a i c^2 := by simp [sq]
    rw [e] at h2
    have hn : 0 ≤ ∑ c,a i c^2 := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  simp only [pairD,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,sum_inner]
  calc ∑ i,⟪legOp (qm (a i)) r (legOp (qm (a i)) l K), K⟫
      ≤ ∑ i,⟪legOp (qm (a i)) l K, K⟫ := by
        refine sum_le_sum fun i _ => ?_
        rw [pairD_term c0 (a i) h,inner_qm_eq c0]
        refine (norm_sm_le c0 (a i) r _).trans ?_
        exact mul_le_of_le_one_left (sq_nonneg _) (hai i)
    _ = ⟪legOp (∑ i,qm (a i)) l K, K⟫ := by
        rw [legOp_sum,ContinuousLinearMap.sum_apply,sum_inner]
    _ ≤ 1*‖K‖^2 := by
        refine inner_legOp_le _ l (fun w => ?_) K
        have e : ∑ c,∑ s,w c*(∑ i,qm (a i)) c s*w s=∑ i,∑ c,∑ s,w c*qm (a i) c s*w s := by
          simp only [Matrix.sum_apply,mul_sum,sum_mul]
          exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
        rw [e,one_mul]
        simp only [qm_form]
        exact ha w
    _ = ‖K‖^2 := one_mul _

theorem pairD_symm {r l : Fin j} (h : r ≠ l) (K L : Ten J j) : ⟪pairD a r l K, L⟫=⟪K, pairD a r l L⟫ := by
  simp only [pairD,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,sum_inner,inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_legOp,qm_transpose,inner_legOp,qm_transpose]
  have hc := congrArg (fun T => T L) (legOp_comm (qm (a i)) (qm (a i)) h)
  simp only [ContinuousLinearMap.comp_apply] at hc
  rw [hc]

/-- **Cauchy–Schwarz for a positive symmetric form, and the norm bound.**
If `T` is symmetric with `0≤⟨Tx,x⟩≤‖x‖²`, then `‖Tx‖≤‖x‖`. -/
theorem norm_le_of_form {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (T : V →L[ℝ] V)
    (hs : ∀ x y,⟪T x, y⟫=⟪x, T y⟫) (h0 : ∀ x,0 ≤ ⟪T x, x⟫) (h1 : ∀ x,⟪T x, x⟫ ≤ ‖x‖^2) (x : V) :
    ‖T x‖ ≤ ‖x‖ := by
  -- `⟨Tx,y⟩²≤⟨Tx,x⟩⟨Ty,y⟩`
  have cs : ∀ y,⟪T x, y⟫^2 ≤ ⟪T x, x⟫*⟪T y, y⟫ := by
    intro y
    have hq : ∀ t : ℝ,0 ≤ ⟪T y, y⟫*(t*t)+2*⟪T x, y⟫*t+⟪T x, x⟫ := by
      intro t
      have := h0 (x+t • y)
      simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
        conj_trivial] at this
      rw [hs y x,← real_inner_comm y (T x)] at this
      calc (0:ℝ) ≤ _ := this
        _ = _ := by ring
    have := discrim_le_zero hq
    simp only [discrim] at this; nlinarith
  have h := cs (T x)
  rw [real_inner_self_eq_norm_sq] at h
  have hT : ⟪T (T x), T x⟫ ≤ ‖T x‖^2 := h1 _
  have hx : ⟪T x, x⟫ ≤ ‖x‖^2 := h1 _
  have hx0 := h0 x
  have h' : (‖T x‖^2)^2 ≤ ‖x‖^2*‖T x‖^2 :=
    h.trans (mul_le_mul hx hT (h0 _) (sq_nonneg _))
  have hn : ‖T x‖^2 ≤ ‖x‖^2 := by
    rcases (sq_nonneg (‖T x‖)).lt_or_eq with hp|hp
    · nlinarith
    · rw [← hp]; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp hn

theorem pairD_norm_le (c0 : J) (ha : ∀ w : J → ℝ,∑ i,(∑ c,a i c*w c)^2 ≤ ∑ c,w c^2) {r l : Fin j} (h : r ≠ l)
    (K : Ten J j) : ‖pairD a r l K‖ ≤ ‖K‖ :=
  norm_le_of_form _ (pairD_symm a h) (pairD_nonneg a c0 h) (pairD_le a c0 ha h) K

/-! ### The `M`-energy of le:gr-V -/

/-- `𝖣_p` commutes with an operator on a third leg. -/
theorem pairD_comm_leg (B : Matrix J J ℝ) {r l m : Fin j} (hr : r ≠ m) (hl : l ≠ m) (K : Ten J j) :
    pairD a r l (legOp B m K)=legOp B m (pairD a r l K) := by
  simp only [pairD,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  have h1 := congrArg (fun T => T K) (legOp_comm (qm (a i)) B hl)
  have h2 := congrArg (fun T => T (legOp (qm (a i)) l K)) (legOp_comm (qm (a i)) B hr)
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  rw [h1,h2]

/-- Marked pairs `a<b`. -/
def pairs (j : ℕ) : Finset (Fin j × Fin j) := univ.filter fun p => p.1<p.2

theorem pairs_ne {p : Fin j × Fin j} (hp : p ∈ pairs j) : p.1 ≠ p.2 := ne_of_lt (mem_filter.mp hp).2

theorem card_pairs_le : (pairs j).card ≤ j^2 :=
  (card_filter_le _ _).trans (by simp [sq])

/-- The pairs not meeting leg `l`. -/
def pairsOff (j : ℕ) (l : Fin j) : Finset (Fin j × Fin j) := (pairs j).filter fun p => p.1 ≠ l ∧ p.2 ≠ l

variable (A : Matrix J J ℝ) (ε : ℝ)

/-- `𝖢_j=∑_l(A)_l` with `A=C^T`. -/
noncomputable def cSum : Ten J j →L[ℝ] Ten J j := ∑ l,legOp A l

/-- `∑_{a<b}𝖣_{ab}`. -/
noncomputable def dSum : Ten J j →L[ℝ] Ten J j := ∑ p ∈ pairs j,pairD a p.1 p.2

/-- `𝖯_j=3∑_{a<b}𝖣_{ab}((C^T)_a+(C^T)_b)`. -/
noncomputable def pOp : Ten J j →L[ℝ] Ten J j :=
  (3:ℝ) • ∑ p ∈ pairs j,(pairD a p.1 p.2).comp (legOp A p.1+legOp A p.2)

/-- `𝖡_j=𝖢_j+ε𝖯_j`. -/
noncomputable def bOp : Ten J j →L[ℝ] Ten J j := cSum A+ε • pOp a A

/-- `M=I-3ε∑_{a<b}𝖣_{ab}`. -/
noncomputable def mOp : Ten J j →L[ℝ] Ten J j := 1-(3*ε) • dSum a

/-- `X_l=I-3ε∑_{a<b,\ l∉\{a,b\}}𝖣_{ab}`. -/
noncomputable def xOp (l : Fin j) : Ten J j →L[ℝ] Ten J j :=
  1-(3*ε) • ∑ p ∈ pairsOff j l,pairD a p.1 p.2

theorem split3 {M : Type*} [AddCommMonoid M] (f : Fin j → M) {p1 p2 : Fin j} (h : p1 ≠ p2) :
    ∑ l,f l=f p1+f p2+∑ l,if l ≠ p1 ∧ l ≠ p2 then f l else 0 := by
  have e : ∀ l,f l=(if l=p1 then f l else 0)+(if l=p2 then f l else 0)+
      (if l ≠ p1 ∧ l ≠ p2 then f l else 0) := by
    intro l
    by_cases h1 : l=p1
    · subst h1; simp [h]
    · by_cases h2 : l=p2
      · subst h2; simp [h1]
      · simp [h1,h2]
  rw [sum_congr rfl fun l _ => e l,sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq']
  simp

/-- **The first-order cancellation:** `M𝖡=∑_l(C^T)_lX_l-3ε²(∑𝖣)𝖯`. -/
theorem mB_eq (K : Ten J j) :
    mOp a ε (bOp a A ε K)=∑ l,legOp A l (xOp a ε l K)-(3*ε^2) • dSum a (pOp a A K) := by
  -- `∑_p∑_l𝖣_pA_l-∑_p𝖣_p(A_{p1}+A_{p2})=∑_l∑_{p∌l}A_l𝖣_p`
  have key : ∑ p ∈ pairs j,∑ l,pairD a p.1 p.2 (legOp A l K)=
      ∑ p ∈ pairs j,pairD a p.1 p.2 (legOp A p.1 K+legOp A p.2 K)+
        ∑ l,legOp A l (∑ p ∈ pairsOff j l,pairD a p.1 p.2 K) := by
    have h1 : ∀ p ∈ pairs j,∑ l,pairD a p.1 p.2 (legOp A l K)=
        pairD a p.1 p.2 (legOp A p.1 K+legOp A p.2 K)+
          ∑ l,if l ≠ p.1 ∧ l ≠ p.2 then legOp A l (pairD a p.1 p.2 K) else 0 := by
      intro p hp
      rw [split3 _ (pairs_ne hp),map_add]
      congr 1
      refine sum_congr rfl fun l _ => ?_
      split_ifs with hl
      · exact pairD_comm_leg a A (Ne.symm hl.1) (Ne.symm hl.2) K
      · rfl
    rw [sum_congr rfl h1,sum_add_distrib]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [map_sum,pairsOff,sum_filter]
    simp only [ne_comm]
  have hb : bOp a A ε K=∑ l,legOp A l K+ε • ((3:ℝ) • ∑ p ∈ pairs j,pairD a p.1 p.2 (legOp A p.1 K+legOp A p.2 K)) := by
    simp [bOp,cSum,pOp,ContinuousLinearMap.sum_apply]
  have hp : pOp a A K=(3:ℝ) • ∑ p ∈ pairs j,pairD a p.1 p.2 (legOp A p.1 K+legOp A p.2 K) := by
    simp [pOp,ContinuousLinearMap.sum_apply]
  have hm : ∀ y : Ten J j,mOp a ε y=y-(3*ε) • dSum a y := fun y => by simp [mOp]
  have hT : dSum a (∑ l,legOp A l K)=∑ p ∈ pairs j,∑ l,pairD a p.1 p.2 (legOp A l K) := by
    simp [dSum,ContinuousLinearMap.sum_apply,map_sum]; exact sum_comm
  have hx : ∑ l,legOp A l (xOp a ε l K)=∑ l,legOp A l K-(3*ε) • ∑ l,legOp A l (∑ p ∈ pairsOff j l,pairD a p.1 p.2 K) := by
    simp [xOp,ContinuousLinearMap.sum_apply,map_sub,map_smul,sum_sub_distrib,smul_sum]
  rw [hm,hb,map_add,map_smul,map_smul,hT,hx,hp,map_smul,key]
  module

/-! ### The sign of the first-order part -/

omit [Fintype I] in
/-- The coordinate projection `e_ce_c^T`. -/
def ec (c : J) : Matrix J J ℝ := fun x y => if x=c ∧ y=c then 1 else 0

omit [Fintype I] in
theorem diag_eq_sum (g : J → ℝ) : Matrix.diagonal g=∑ c,g c • ec c := by
  ext x y
  simp only [Matrix.diagonal_apply,Matrix.sum_apply,Matrix.smul_apply,ec,smul_eq_mul,mul_ite,mul_one,mul_zero]
  by_cases h : x=y
  · subst h; simp
  · rw [if_neg h,sum_eq_zero]; intro c _; rw [if_neg]; rintro ⟨rfl,rfl⟩; exact h rfl

omit [Fintype I] in
theorem ec_mul (c : J) : ec c*ec c=ec c := by
  ext x y; simp only [Matrix.mul_apply,ec]
  by_cases hx : x=c <;> by_cases hy : y=c <;> simp [hx,hy]

omit [Fintype I] in
theorem ec_transpose (c : J) : (ec c).transpose=ec c := by
  ext x y; simp [ec,and_comm]

omit [Fintype I] in
/-- **The real part of `(C^T)_lX_l` is `-Γ_lX_l≤0`** when `C+C^T=-2diag(g)`,
`g≥0`, and `X` is symmetric, nonnegative and commutes with leg `l`. -/
theorem leg_X_nonpos (g : J → ℝ) (hg : ∀ c,0 ≤ g c) (hA : A+A.transpose=-(2:ℝ) • Matrix.diagonal g)
    (l : Fin j) (X : Ten J j →L[ℝ] Ten J j) (hXs : ∀ x y,⟪X x, y⟫=⟪x, X y⟫) (hX0 : ∀ y,0 ≤ ⟪X y, y⟫)
    (hXc : ∀ (B : Matrix J J ℝ) y,X (legOp B l y)=legOp B l (X y)) (K : Ten J j) :
    ⟪legOp A l (X K), K⟫ ≤ 0 := by
  have h1 : ⟪legOp A.transpose l (X K), K⟫=⟪legOp A l (X K), K⟫ := by
    rw [inner_legOp,Matrix.transpose_transpose,hXs,real_inner_comm,hXc]
  have h2 : ⟪legOp (A+A.transpose) l (X K), K⟫=2*⟪legOp A l (X K), K⟫ := by
    rw [legOp_add,ContinuousLinearMap.add_apply,inner_add_left,h1]; ring
  have h3 : 0 ≤ ⟪legOp (Matrix.diagonal g) l (X K), K⟫ := by
    rw [diag_eq_sum,legOp_sum,ContinuousLinearMap.sum_apply,sum_inner]
    refine sum_nonneg fun c _ => ?_
    rw [legOp_smul,ContinuousLinearMap.smul_apply,real_inner_smul_left]
    refine mul_nonneg (hg c) ?_
    rw [← ec_mul,← legOp_mul,ContinuousLinearMap.comp_apply,inner_legOp,ec_transpose,← hXc]
    exact hX0 _
  rw [hA,legOp_smul,ContinuousLinearMap.smul_apply,real_inner_smul_left] at h2
  linarith

/-! ### Bounds -/

variable {a}
variable (c0 : J) (ha : ∀ w : J → ℝ,∑ i,(∑ c,a i c*w c)^2 ≤ ∑ c,w c^2)
include c0 ha

theorem dSum_norm_le (y : Ten J j) : ‖dSum a y‖ ≤ (pairs j).card*‖y‖ := by
  simp only [dSum,ContinuousLinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p hp => pairD_norm_le a c0 ha (pairs_ne hp) y

theorem pOp_norm_le {c₀ : ℝ} (hc : ∀ (r : Fin j) (y : Ten J j),‖legOp A r y‖ ≤ c₀*‖y‖) (K : Ten J j) :
    ‖pOp a A K‖ ≤ 3*((pairs j).card*(2*c₀*‖K‖)) := by
  simp only [pOp,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply,norm_smul,Real.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by norm_num)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => (pairD_norm_le a c0 ha (pairs_ne hp) _).trans ?_
  refine (norm_add_le _ _).trans ?_
  linarith [hc p.1 K,hc p.2 K]

theorem dSum_nonneg (y : Ten J j) : 0 ≤ ⟪dSum a y, y⟫ := by
  simp only [dSum,ContinuousLinearMap.sum_apply,sum_inner]
  exact sum_nonneg fun p hp => pairD_nonneg a c0 (pairs_ne hp) y

omit c0 ha in
theorem dSum_symm (y z : Ten J j) : ⟪dSum a y, z⟫=⟪y, dSum a z⟫ := by
  simp only [dSum,ContinuousLinearMap.sum_apply,sum_inner,inner_sum]
  exact sum_congr rfl fun p hp => pairD_symm a (pairs_ne hp) y z

theorem off_le (l : Fin j) (y : Ten J j) :
    ⟪∑ p ∈ pairsOff j l,pairD a p.1 p.2 y, y⟫ ≤ (pairs j).card*‖y‖^2 := by
  rw [sum_inner]
  calc ∑ p ∈ pairsOff j l,⟪pairD a p.1 p.2 y, y⟫ ≤ ∑ _p ∈ pairsOff j l,‖y‖^2 :=
        sum_le_sum fun p hp => pairD_le a c0 ha (pairs_ne (mem_filter.mp hp).1) y
    _ = (pairsOff j l).card*‖y‖^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (pairs j).card*‖y‖^2 := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_filter_le _ _) (sq_nonneg _)

/-- **The `M`-energy inequality of le:gr-V:** for `ε≥0`, `6εN≤1` (`N` the
number of marked pairs) and `‖(C^T)_ry‖≤c₀‖y‖`,
`⟨M𝖡K,K⟩≤36ε²N²c₀⟨MK,K⟩`. -/
theorem mB_le (g : J → ℝ) (hg : ∀ c,0 ≤ g c) (hA : A+A.transpose=-(2:ℝ) • Matrix.diagonal g)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc : ∀ (r : Fin j) (y : Ten J j),‖legOp A r y‖ ≤ c₀*‖y‖)
    (hε : 0 ≤ ε) (hεN : 6*ε*(pairs j).card ≤ 1) (K : Ten J j) :
    ⟪mOp a ε (bOp a A ε K), K⟫ ≤ 36*ε^2*(pairs j).card^2*c₀*⟪mOp a ε K, K⟫ := by
  set N : ℝ := ((pairs j).card : ℝ) with hNd
  have hN : 0 ≤ N := Nat.cast_nonneg _
  -- the first-order part is nonpositive
  have hX : ∀ l,⟪legOp A l (xOp a ε l K), K⟫ ≤ 0 := by
    intro l
    refine leg_X_nonpos A g hg hA l _ (fun x y => ?_) (fun y => ?_) (fun B y => ?_) K
    · simp only [xOp,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sum_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        sum_inner,inner_sum]
      congr 2
      exact sum_congr rfl fun p hp => pairD_symm a (pairs_ne (mem_filter.mp hp).1) x y
    · simp only [xOp,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
        inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,ContinuousLinearMap.sum_apply]
      have h5 := off_le c0 ha l y
      rw [← hNd] at h5
      have : 3*ε*N ≤ 1 := by linarith
      nlinarith [sq_nonneg ‖y‖, mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ 3*ε)]
    · simp only [xOp,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sum_apply,map_sub,map_smul,map_sum]
      congr 2
      refine sum_congr rfl fun p hp => ?_
      have hp' := (mem_filter.mp hp).2
      exact pairD_comm_leg a B hp'.1 hp'.2 y
  -- the second-order part
  have h2 : |⟪dSum a (pOp a A K), K⟫| ≤ N*(3*(N*(2*c₀*‖K‖)))*‖K‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((dSum_norm_le c0 ha _).trans (mul_le_mul_of_nonneg_left (pOp_norm_le A c0 ha hc K) hN)) (norm_nonneg _))
  have hm : (1-3*ε*N)*‖K‖^2 ≤ ⟪mOp a ε K, K⟫ := by
    simp only [mOp,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
      inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    have : ⟪dSum a K, K⟫ ≤ N*‖K‖^2 := by
      simp only [dSum,ContinuousLinearMap.sum_apply,sum_inner]
      calc ∑ p ∈ pairs j,⟪pairD a p.1 p.2 K, K⟫ ≤ ∑ _p ∈ pairs j,‖K‖^2 :=
            sum_le_sum fun p hp => pairD_le a c0 ha (pairs_ne hp) K
        _ = N*‖K‖^2 := by rw [sum_const,nsmul_eq_mul]
    nlinarith
  rw [mB_eq,inner_sub_left,sum_inner,real_inner_smul_left]
  have hs : ∑ l,⟪legOp A l (xOp a ε l K), K⟫ ≤ 0 := sum_nonpos fun l _ => hX l
  have h2' := (abs_le.mp h2).1
  have hK : 0 ≤ ‖K‖^2 := sq_nonneg _
  have e1 : 1/2*‖K‖^2 ≤ ⟪mOp a ε K, K⟫ := le_trans (by nlinarith) hm
  have hk : 0 ≤ 36*ε^2*N^2*c₀ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left e1 hk]

/-- **Lemma le:gr-V** (forward propagation): for `ε≥0`, `6εN≤1`, `t≥0`,
`‖e^{t𝖡_j}K‖²≤2e^{72ε²N²c₀t}‖K‖²`, with `N≤j²` marked pairs. -/
theorem gr_V (g : J → ℝ) (hg : ∀ c,0 ≤ g c) (hA : A+A.transpose=-(2:ℝ) • Matrix.diagonal g)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc : ∀ (r : Fin j) (y : Ten J j),‖legOp A r y‖ ≤ c₀*‖y‖)
    (hε : 0 ≤ ε) (hεN : 6*ε*(pairs j).card ≤ 1) (K : Ten J j) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • bOp a A ε) K‖^2 ≤
      2*Real.exp (2*(36*ε^2*(pairs j).card^2*c₀)*t)*‖K‖^2 := by
  have hMs : ∀ v w : Ten J j,⟪mOp a ε v, w⟫=⟪v, mOp a ε w⟫ := by
    intro v w
    simp only [mOp,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
      inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,dSum_symm]
  have hlo : ∀ v : Ten J j,1/2*‖v‖^2 ≤ ⟪mOp a ε v, v⟫ := by
    intro v
    simp only [mOp,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
      inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    have : ⟪dSum a v, v⟫ ≤ (pairs j).card*‖v‖^2 := by
      simp only [dSum,ContinuousLinearMap.sum_apply,sum_inner]
      calc ∑ p ∈ pairs j,⟪pairD a p.1 p.2 v, v⟫ ≤ ∑ _p ∈ pairs j,‖v‖^2 :=
            sum_le_sum fun p hp => pairD_le a c0 ha (pairs_ne hp) v
        _ = (pairs j).card*‖v‖^2 := by rw [sum_const,nsmul_eq_mul]
    have hN : (0:ℝ) ≤ (pairs j).card := Nat.cast_nonneg _
    nlinarith [sq_nonneg ‖v‖]
  have hhi : ∀ v : Ten J j,⟪mOp a ε v, v⟫ ≤ 1*‖v‖^2 := by
    intro v
    simp only [mOp,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
      inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    nlinarith [dSum_nonneg c0 ha v]
  have h := SlabHeat3D.FiniteMin.exp_energy_bound (bOp a A ε) (mOp a ε) hMs hlo hhi
    (mB_le A ε c0 ha g hg hA hc₀ hc hε hεN) K ht
  linarith

end SlabHeat3D.Tensor
