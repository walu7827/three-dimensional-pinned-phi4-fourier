import SlabHeat3D.M4GrV
import SlabHeat3D.M4Energy

/-!
# M4: le:gr-V on a set of legs and a set of marked pairs

growing.tex, before Lemma le:gr-read: "Let `V^{(I)}(t)=U_I(t)^{⊗3}⊗V_{j-3}(t)`,
where only the three marked legs are free", and in the proof of (iii): "The
difference of generators contains only pairs meeting `I`". The generator of
`V^{(I)}` is `𝖢_j+ε𝖯` with the pairs not meeting `I`, and its part on the
unread legs is `V_{j-3}`. Both are bounded by the proof of Lemma le:gr-V
("The adjoint is treated in the same way"), which we redo here for one-leg
terms on a set `L` of legs and marked pairs `S` inside `L`:
`𝖡_{L,S}=∑_{l∈L}(C^T)_l+3ε∑_{p∈S}𝖣_p((C^T)_{p_1}+(C^T)_{p_2})`,
`M=I-3ε∑_{p∈S}𝖣_p`. With `L` all legs and `S` all pairs this is `𝖡_j`.
-/

namespace SlabHeat3D.Tensor
open Function Finset

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {I : Type*} [Fintype I] (a : I → J → ℝ)
variable (L : Finset (Fin j)) (S : Finset (Fin j × Fin j))

/-- The pairs of `S` not meeting leg `l`. -/
def subOff (l : Fin j) : Finset (Fin j × Fin j) := S.filter fun p => p.1 ≠ l ∧ p.2 ≠ l

variable (A : Matrix J J ℝ) (ε : ℝ)

noncomputable def cSumL : Ten J j →L[ℝ] Ten J j := ∑ l ∈ L,legOp A l

noncomputable def dSumS : Ten J j →L[ℝ] Ten J j := ∑ p ∈ S,pairD a p.1 p.2

noncomputable def pOpS : Ten J j →L[ℝ] Ten J j :=
  (3:ℝ) • ∑ p ∈ S,(pairD a p.1 p.2).comp (legOp A p.1+legOp A p.2)

/-- `𝖡_{L,S}`. -/
noncomputable def bOpLS : Ten J j →L[ℝ] Ten J j := cSumL L A+ε • pOpS a S A

noncomputable def mOpS : Ten J j →L[ℝ] Ten J j := 1-(3*ε) • dSumS a S

noncomputable def xOpS (l : Fin j) : Ten J j →L[ℝ] Ten J j :=
  1-(3*ε) • ∑ p ∈ subOff S l,pairD a p.1 p.2

theorem split3L {M : Type*} [AddCommMonoid M] (f : Fin j → M) {p1 p2 : Fin j} (h : p1 ≠ p2)
    (h1 : p1 ∈ L) (h2 : p2 ∈ L) :
    ∑ l ∈ L,f l=f p1+f p2+∑ l ∈ L,if l ≠ p1 ∧ l ≠ p2 then f l else 0 := by
  have e : ∀ l,f l=(if l=p1 then f l else 0)+(if l=p2 then f l else 0)+
      (if l ≠ p1 ∧ l ≠ p2 then f l else 0) := by
    intro l
    by_cases h1 : l=p1
    · subst h1; simp [h]
    · by_cases h2 : l=p2
      · subst h2; simp [h1]
      · simp [h1,h2]
  rw [sum_congr rfl fun l _ => e l,sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq']
  simp [h1,h2]

variable {S L}
variable (hS : S ⊆ pairs j) (hSL : ∀ p ∈ S,p.1 ∈ L ∧ p.2 ∈ L)
include hS

theorem sub_ne {p : Fin j × Fin j} (hp : p ∈ S) : p.1 ≠ p.2 := pairs_ne (hS hp)

include hSL in
/-- **The first-order cancellation** for `𝖡_{L,S}`. -/
theorem mB_eqLS (K : Ten J j) :
    mOpS a S ε (bOpLS a L S A ε K)=∑ l ∈ L,legOp A l (xOpS a S ε l K)-(3*ε^2) • dSumS a S (pOpS a S A K) := by
  have key : ∑ p ∈ S,∑ l ∈ L,pairD a p.1 p.2 (legOp A l K)=
      ∑ p ∈ S,pairD a p.1 p.2 (legOp A p.1 K+legOp A p.2 K)+
        ∑ l ∈ L,legOp A l (∑ p ∈ subOff S l,pairD a p.1 p.2 K) := by
    have h1 : ∀ p ∈ S,∑ l ∈ L,pairD a p.1 p.2 (legOp A l K)=
        pairD a p.1 p.2 (legOp A p.1 K+legOp A p.2 K)+
          ∑ l ∈ L,if l ≠ p.1 ∧ l ≠ p.2 then legOp A l (pairD a p.1 p.2 K) else 0 := by
      intro p hp
      rw [split3L L _ (sub_ne hS hp) (hSL p hp).1 (hSL p hp).2,map_add]
      congr 1
      refine sum_congr rfl fun l _ => ?_
      split_ifs with hl
      · exact pairD_comm_leg a A (Ne.symm hl.1) (Ne.symm hl.2) K
      · rfl
    rw [sum_congr rfl h1,sum_add_distrib]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [map_sum,subOff,sum_filter]
    simp only [ne_comm]
  have hb : bOpLS a L S A ε K=∑ l ∈ L,legOp A l K+
      ε • ((3:ℝ) • ∑ p ∈ S,pairD a p.1 p.2 (legOp A p.1 K+legOp A p.2 K)) := by
    simp [bOpLS,cSumL,pOpS,ContinuousLinearMap.sum_apply]
  have hp : pOpS a S A K=(3:ℝ) • ∑ p ∈ S,pairD a p.1 p.2 (legOp A p.1 K+legOp A p.2 K) := by
    simp [pOpS,ContinuousLinearMap.sum_apply]
  have hm : ∀ y : Ten J j,mOpS a S ε y=y-(3*ε) • dSumS a S y := fun y => by simp [mOpS]
  have hT : dSumS a S (∑ l ∈ L,legOp A l K)=∑ p ∈ S,∑ l ∈ L,pairD a p.1 p.2 (legOp A l K) := by
    simp [dSumS,ContinuousLinearMap.sum_apply,map_sum]; exact sum_comm
  have hx : ∑ l ∈ L,legOp A l (xOpS a S ε l K)=
      ∑ l ∈ L,legOp A l K-(3*ε) • ∑ l ∈ L,legOp A l (∑ p ∈ subOff S l,pairD a p.1 p.2 K) := by
    simp [xOpS,ContinuousLinearMap.sum_apply,map_sub,map_smul,sum_sub_distrib,smul_sum]
  rw [hm,hb,map_add,map_smul,map_smul,hT,hx,hp,map_smul,key]
  module

variable {a}
variable (c0 : J) (ha : ∀ w : J → ℝ,∑ i,(∑ c,a i c*w c)^2 ≤ ∑ c,w c^2)
include c0 ha

theorem dSumS_norm_le (y : Ten J j) : ‖dSumS a S y‖ ≤ S.card*‖y‖ := by
  simp only [dSumS,ContinuousLinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p hp => pairD_norm_le a c0 ha (sub_ne hS hp) y

theorem pOpS_norm_le {c₀ : ℝ} (hc : ∀ (r : Fin j) (y : Ten J j),‖legOp A r y‖ ≤ c₀*‖y‖) (K : Ten J j) :
    ‖pOpS a S A K‖ ≤ 3*(S.card*(2*c₀*‖K‖)) := by
  simp only [pOpS,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply,norm_smul,Real.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by norm_num)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => (pairD_norm_le a c0 ha (sub_ne hS hp) _).trans ?_
  refine (norm_add_le _ _).trans ?_
  linarith [hc p.1 K,hc p.2 K]

theorem dSumS_nonneg (y : Ten J j) : 0 ≤ ⟪dSumS a S y, y⟫ := by
  simp only [dSumS,ContinuousLinearMap.sum_apply,sum_inner]
  exact sum_nonneg fun p hp => pairD_nonneg a c0 (sub_ne hS hp) y

omit c0 ha in
theorem dSumS_symm (y z : Ten J j) : ⟪dSumS a S y, z⟫=⟪y, dSumS a S z⟫ := by
  simp only [dSumS,ContinuousLinearMap.sum_apply,sum_inner,inner_sum]
  exact sum_congr rfl fun p hp => pairD_symm a (sub_ne hS hp) y z

theorem dSumS_le (y : Ten J j) : ⟪dSumS a S y, y⟫ ≤ S.card*‖y‖^2 := by
  simp only [dSumS,ContinuousLinearMap.sum_apply,sum_inner]
  calc ∑ p ∈ S,⟪pairD a p.1 p.2 y, y⟫ ≤ ∑ _p ∈ S,‖y‖^2 :=
        sum_le_sum fun p hp => pairD_le a c0 ha (sub_ne hS hp) y
    _ = S.card*‖y‖^2 := by rw [sum_const,nsmul_eq_mul]

theorem offS_le (l : Fin j) (y : Ten J j) :
    ⟪∑ p ∈ subOff S l,pairD a p.1 p.2 y, y⟫ ≤ S.card*‖y‖^2 := by
  rw [sum_inner]
  calc ∑ p ∈ subOff S l,⟪pairD a p.1 p.2 y, y⟫ ≤ ∑ _p ∈ subOff S l,‖y‖^2 :=
        sum_le_sum fun p hp => pairD_le a c0 ha (sub_ne hS (mem_filter.mp hp).1) y
    _ = (subOff S l).card*‖y‖^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ S.card*‖y‖^2 := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_filter_le _ _) (sq_nonneg _)

include hSL in
/-- **The `M`-energy inequality** for `𝖡_{L,S}`. -/
theorem mB_leLS (g : J → ℝ) (hg : ∀ c,0 ≤ g c) (hA : A+A.transpose=-(2:ℝ) • Matrix.diagonal g)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc : ∀ (r : Fin j) (y : Ten J j),‖legOp A r y‖ ≤ c₀*‖y‖)
    (hε : 0 ≤ ε) (hεN : 6*ε*S.card ≤ 1) (K : Ten J j) :
    ⟪mOpS a S ε (bOpLS a L S A ε K), K⟫ ≤ 36*ε^2*S.card^2*c₀*⟪mOpS a S ε K, K⟫ := by
  set N : ℝ := (S.card : ℝ) with hNd
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hX : ∀ l,⟪legOp A l (xOpS a S ε l K), K⟫ ≤ 0 := by
    intro l
    refine leg_X_nonpos A g hg hA l _ (fun x y => ?_) (fun y => ?_) (fun B y => ?_) K
    · simp only [xOpS,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sum_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        sum_inner,inner_sum]
      congr 2
      exact sum_congr rfl fun p hp => pairD_symm a (sub_ne hS (mem_filter.mp hp).1) x y
    · simp only [xOpS,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
        inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,ContinuousLinearMap.sum_apply]
      have h5 := offS_le hS c0 ha l y
      rw [← hNd] at h5
      have : 3*ε*N ≤ 1 := by linarith
      nlinarith [sq_nonneg ‖y‖, mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ 3*ε)]
    · simp only [xOpS,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sum_apply,map_sub,map_smul,map_sum]
      congr 2
      refine sum_congr rfl fun p hp => ?_
      have hp' := (mem_filter.mp hp).2
      exact pairD_comm_leg a B hp'.1 hp'.2 y
  have h2 : |⟪dSumS a S (pOpS a S A K), K⟫| ≤ N*(3*(N*(2*c₀*‖K‖)))*‖K‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((dSumS_norm_le hS c0 ha _).trans (mul_le_mul_of_nonneg_left (pOpS_norm_le A hS c0 ha hc K) hN))
      (norm_nonneg _))
  have hm : (1-3*ε*N)*‖K‖^2 ≤ ⟪mOpS a S ε K, K⟫ := by
    simp only [mOpS,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
      inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    have := dSumS_le hS c0 ha K
    nlinarith
  rw [mB_eqLS a A ε hS hSL,inner_sub_left,sum_inner,real_inner_smul_left]
  have hs : ∑ l ∈ L,⟪legOp A l (xOpS a S ε l K), K⟫ ≤ 0 := sum_nonpos fun l _ => hX l
  have h2' := (abs_le.mp h2).1
  have hK : 0 ≤ ‖K‖^2 := sq_nonneg _
  have e1 : 1/2*‖K‖^2 ≤ ⟪mOpS a S ε K, K⟫ := le_trans (by nlinarith) hm
  have hk : 0 ≤ 36*ε^2*N^2*c₀ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left e1 hk]

include hSL in
/-- **le:gr-V for `𝖡_{L,S}`**: `‖e^{t𝖡_{L,S}}K‖²≤2e^{72ε²|S|²c₀t}‖K‖²`. -/
theorem gr_V_LS (g : J → ℝ) (hg : ∀ c,0 ≤ g c) (hA : A+A.transpose=-(2:ℝ) • Matrix.diagonal g)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc : ∀ (r : Fin j) (y : Ten J j),‖legOp A r y‖ ≤ c₀*‖y‖)
    (hε : 0 ≤ ε) (hεN : 6*ε*S.card ≤ 1) (K : Ten J j) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • bOpLS a L S A ε) K‖^2 ≤
      2*Real.exp (2*(36*ε^2*S.card^2*c₀)*t)*‖K‖^2 := by
  have hMs : ∀ v w : Ten J j,⟪mOpS a S ε v, w⟫=⟪v, mOpS a S ε w⟫ := by
    intro v w
    simp only [mOpS,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
      inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,dSumS_symm hS]
  have hlo : ∀ v : Ten J j,1/2*‖v‖^2 ≤ ⟪mOpS a S ε v, v⟫ := by
    intro v
    simp only [mOpS,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
      inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    have := dSumS_le hS c0 ha v
    have hN : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith [sq_nonneg ‖v‖]
  have hhi : ∀ v : Ten J j,⟪mOpS a S ε v, v⟫ ≤ 1*‖v‖^2 := by
    intro v
    simp only [mOpS,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
      inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    nlinarith [dSumS_nonneg hS c0 ha v]
  have h := SlabHeat3D.FiniteMin.exp_energy_bound (bOpLS a L S A ε) (mOpS a S ε) hMs hlo hhi
    (mB_leLS A ε hS hSL c0 ha g hg hA hc₀ hc hε hεN) K ht
  linarith

end SlabHeat3D.Tensor
