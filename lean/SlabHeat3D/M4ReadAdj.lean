import SlabHeat3D.M4ReadThree
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# M4: le:gr-read (iii) for the adjoint propagation, on a leg subset

growing.tex, proof of le:gr-read (iii): "The adjoint is expanded in the same
order." Proof of (iv): "the second by the adjoint form of (iii)", applied to
`B(t)=V_{j-3}(t)E_J`, i.e. to `V_{j-3}` on the legs outside `I`, the legs of
`I` being extra labels on which everything acts as the identity.

For a leg set `L` and pairs `S` inside `L`, the generator `𝖡_{L,S}` (`bOpLS`)
has the adjoint `𝖡_{L,S}^*=∑_{l∈L}(A^T)_l+3ε∑_{p∈S}((A^T)_{p_1}+(A^T)_{p_2})𝖣_p`
(`tOpLS`, `inner_bOpLS`), and `e^{t𝖡^*}=(e^{t𝖡})^*` (`exp_tOpLS`). Relative to
`𝖡^{(J)*}` (only pairs not meeting the read slots `J⊂L`) the propagation
factors as `e^{t𝖡_rest^*}(U(t)^*)^{⊗3}` (`tRef_factor`, `read3_tRef`), and the
difference consists of the pairs meeting `J`, each giving two insertions of
`(A^Ta_i,a_i)` and `(a_i,A^Ta_i)` (`tpair_insert`), read by (ii) (`read_ins2`).
-/

namespace SlabHeat3D.Tensor
open Function Finset FiniteMin

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {I : Type*} [Fintype I] (a : I → J → ℝ) (L : Finset (Fin j)) (S : Finset (Fin j × Fin j))
  (A : Matrix J J ℝ) (ε : ℝ)

/-- **The adjoint generator** `𝖡_{L,S}^*`. -/
noncomputable def tOpLS : Ten J j →L[ℝ] Ten J j :=
  cSumL L A.transpose+ε • ((3:ℝ) • ∑ p ∈ S,(legOp A.transpose p.1+legOp A.transpose p.2).comp (pairD a p.1 p.2))

variable {S} in
theorem inner_bOpLS (hS : S ⊆ pairs j) (x y : Ten J j) :
    ⟪bOpLS a L S A ε x, y⟫=⟪x, tOpLS a L S A ε y⟫ := by
  have hp : ∀ p ∈ S,⟪(pairD a p.1 p.2).comp (legOp A p.1+legOp A p.2) x, y⟫=
      ⟪x, (legOp A.transpose p.1+legOp A.transpose p.2).comp (pairD a p.1 p.2) y⟫ := by
    intro p hp
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply]
    rw [pairD_symm a (pairs_ne (hS hp)),inner_add_left,inner_legOp,inner_legOp,← inner_add_right]
  simp only [bOpLS,tOpLS,cSumL,pOpS,ContinuousLinearMap.add_apply,inner_add_left,inner_add_right,
    ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,ContinuousLinearMap.sum_apply,
    sum_inner,inner_sum,inner_legOp]
  rw [sum_congr rfl hp]

variable {S} in
/-- **`e^{t𝖡^*}=(e^{t𝖡})^*`.** -/
theorem exp_tOpLS (hS : S ⊆ pairs j) (t : ℝ) :
    NormedSpace.exp (t • tOpLS a L S A ε)=ContinuousLinearMap.adjoint (NormedSpace.exp (t • bOpLS a L S A ε)) := by
  have h : tOpLS a L S A ε=ContinuousLinearMap.adjoint (bOpLS a L S A ε) := by
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [real_inner_comm,← inner_bOpLS a L A ε hS,real_inner_comm]
  rw [h,← ContinuousLinearMap.star_eq_adjoint,← ContinuousLinearMap.star_eq_adjoint]
  exact ((NormedSpace.star_exp (t • bOpLS a L S A ε)).trans (by rw [star_smul,star_trivial])).symm

variable {S} in
theorem inner_exp_tOpLS (hS : S ⊆ pairs j) (t : ℝ) (x y : Ten J j) :
    ⟪NormedSpace.exp (t • bOpLS a L S A ε) x, y⟫=⟪x, NormedSpace.exp (t • tOpLS a L S A ε) y⟫ := by
  rw [exp_tOpLS a L A ε hS,ContinuousLinearMap.adjoint_inner_right]

variable {S} in
theorem norm_exp_tOpLS (hS : S ⊆ pairs j) (t : ℝ) :
    ‖NormedSpace.exp (t • tOpLS a L S A ε)‖=‖NormedSpace.exp (t • bOpLS a L S A ε)‖ := by
  rw [exp_tOpLS a L A ε hS,LinearIsometryEquiv.norm_map]

/-! ### The reference propagation `V^{(J)*}` -/

variable (s : Fin 3 → Fin j)

/-- The pairs of `S` not meeting the read slots. -/
def offS : Finset (Fin j × Fin j) := S.filter fun p => p.1 ∉ slotSet s ∧ p.2 ∉ slotSet s

theorem offS_sub : offS S s ⊆ S := filter_subset _ _

noncomputable def tRef : Ten J j →L[ℝ] Ten J j := tOpLS a L (offS S s) A ε

noncomputable def tRest : Ten J j →L[ℝ] Ten J j := tOpLS a (L \ slotSet s) (offS S s) A ε

theorem tRef_split (hsL : slotSet s ⊆ L) : tRef a L S A ε s=cSumL (slotSet s) A.transpose+tRest a L S A ε s := by
  simp only [tRef,tRest,tOpLS,cSumL]
  rw [← add_assoc,← Finset.sum_sdiff hsL,add_comm (∑ x ∈ L \ slotSet s,_)]

variable {s} in
theorem tRest_comm_slot {r : Fin j} (hr : r ∈ slotSet s) (M : Matrix J J ℝ) :
    Commute (legOp M r) (tRest a L S A ε s) := by
  have hl : ∀ l ∈ L \ slotSet s,r ≠ l := fun l hl e => (mem_sdiff.mp hl).2 (e ▸ hr)
  have hp : ∀ p ∈ offS S s,p.1 ≠ r ∧ p.2 ≠ r := fun p hp =>
    ⟨fun e => (mem_filter.mp hp).2.1 (e ▸ hr),fun e => (mem_filter.mp hp).2.2 (e ▸ hr)⟩
  have c1 : ∀ l ∈ L \ slotSet s,Commute (legOp M r) (legOp A.transpose l) :=
    fun l hl' => legOp_commute M A.transpose (hl l hl')
  have c2 : ∀ p ∈ offS S s,Commute (legOp M r) (pairD a p.1 p.2) := by
    intro p hp'
    ext K : 1
    exact (pairD_comm_leg a M (hp p hp').1 (hp p hp').2 K).symm
  have c3 : ∀ p ∈ offS S s,Commute (legOp M r)
      ((legOp A.transpose p.1+legOp A.transpose p.2).comp (pairD a p.1 p.2)) := by
    intro p hp'
    exact ((legOp_commute M A.transpose (hp p hp').1.symm).add_right
      (legOp_commute M A.transpose (hp p hp').2.symm)).mul_right (c2 p hp')
  unfold tRest tOpLS
  refine Commute.add_right ?_ ?_
  · unfold cSumL; exact Commute.sum_right _ _ _ c1
  · refine commute_smul_right (commute_smul_right ?_ 3) ε
    exact Commute.sum_right _ _ _ c3

/-- **`e^{t𝖡^{(J)*}}=e^{t𝖡_rest^*}(U(t)^*)^{⊗3}`.** -/
theorem tRef_factor (hs : Injective s) (hsL : slotSet s ⊆ L) (t : ℝ) :
    NormedSpace.exp (t • tRef a L S A ε s)=NormedSpace.exp (t • tRest a L S A ε s) *
      (legOp (flowMat A.transpose t) (s 0)*legOp (flowMat A.transpose t) (s 1)*
        legOp (flowMat A.transpose t) (s 2)) := by
  let +nondep : NormedAlgebra ℚ (Ten J j →L[ℝ] Ten J j) := .restrictScalars ℚ ℝ _
  set B := A.transpose
  have hU : ∀ k,Commute (t • legOp B (s k)) (t • tRest a L S A ε s) := fun k =>
    commute_smul_right (commute_smul_left (tRest_comm_slot a L S A ε (mem_image_of_mem s (mem_univ k)) B) t) t
  have h01 : Commute (t • legOp B (s 0)) (t • legOp B (s 1)) :=
    commute_smul_right (commute_smul_left (legOp_commute B B (hs.ne (show (0:Fin 3) ≠ 1 by decide))) t) t
  have h02 : Commute (t • legOp B (s 0)) (t • legOp B (s 2)) :=
    commute_smul_right (commute_smul_left (legOp_commute B B (hs.ne (show (0:Fin 3) ≠ 2 by decide))) t) t
  have h12 : Commute (t • legOp B (s 1)) (t • legOp B (s 2)) :=
    commute_smul_right (commute_smul_left (legOp_commute B B (hs.ne (show (1:Fin 3) ≠ 2 by decide))) t) t
  rw [tRef_split a L S A ε s hsL,cSum_slots s B hs,smul_add,smul_add,smul_add,add_comm,
    NormedSpace.exp_add_of_commute (((hU 0).add_left (hU 1)).add_left (hU 2)).symm,
    NormedSpace.exp_add_of_commute (h02.add_left h12),NormedSpace.exp_add_of_commute h01,
    exp_legOp,exp_legOp,exp_legOp]

theorem expTRest_comm_slot (t : ℝ) (M : Matrix J J ℝ) (k : Fin 3) :
    (NormedSpace.exp (t • tRest a L S A ε s)).comp (legOp M (s k))=
      (legOp M (s k)).comp (NormedSpace.exp (t • tRest a L S A ε s)) := by
  let +nondep : NormedAlgebra ℚ (Ten J j →L[ℝ] Ten J j) := .restrictScalars ℚ ℝ _
  have h := (commute_smul_right (tRest_comm_slot a L S A ε (mem_image_of_mem s (mem_univ k)) M) t).exp_right
  exact h.eq.symm

/-- **The reading of `V^{(J)}(t)^*`.** -/
theorem read3_tRef (hs : Injective s) (hsL : slotSet s ⊆ L) {ι : Type*} [Fintype ι] (d : J)
    (c : Fin 3 → ι → J → ℝ) (t : ℝ) (f : Ten J j) :
    ∑ q : ι × (Rest s → J),read3 s hs c (NormedSpace.exp (t • tRef a L S A ε s) f) q^2 ≤
      ‖NormedSpace.exp (t • tRest a L S A ε s)‖^2*∑ q : ι × (Rest s → J),read3 s hs c
        (u3 s (flowMat A.transpose t) f) q^2 := by
  rw [tRef_factor a L S A ε s hs hsL t]
  exact read3_comm s hs d c _ (fun M k => expTRest_comm_slot a L S A ε s t M k) _

/-! ### The difference of generators -/

theorem tgen_diff : tOpLS a L S A ε-tRef a L S A ε s=
    (ε*3) • ∑ p ∈ S \ offS S s,(legOp A.transpose p.1+legOp A.transpose p.2).comp (pairD a p.1 p.2) := by
  simp only [tRef,tOpLS]
  rw [← sum_sdiff (offS_sub S s)]
  module

theorem tmeets_of_mem {p : Fin j × Fin j} (hp : p ∈ S \ offS S s) : p.1 ∈ slotSet s ∨ p.2 ∈ slotSet s := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  by_contra h
  push_neg at h
  exact h2 (mem_filter.mpr ⟨h1,h⟩)

theorem legOp_colMat (M : Matrix J J ℝ) (d : J) (v : J → ℝ) (r : Fin j) (Z : Ten J j) :
    legOp M r (legOp (colMat d v) r Z)=legOp (colMat d (M.mulVec v)) r Z := by
  have e : M*colMat d v=colMat d (M.mulVec v) := by
    ext x y; simp [colMat,Matrix.mul_apply,Matrix.mulVec,dotProduct]
  rw [← ContinuousLinearMap.comp_apply,legOp_mul,e]

/-- **`((M)_{p_1}+(M)_{p_2})𝖣_pY` as two insertions.** -/
theorem tpair_insert (d : J) (M : Matrix J J ℝ) {r l : Fin j} (h : r ≠ l) (Y : Ten J j) :
    (legOp M r+legOp M l) (pairD a r l Y)=
      ∑ i,legOp (colMat d (M.mulVec (a i))) r (legOp (colMat d (a i)) l (wP d a r l Y i))+
      ∑ i,legOp (colMat d (a i)) r (legOp (colMat d (M.mulVec (a i))) l (wP d a r l Y i)) := by
  rw [pairD_insert d a h,ContinuousLinearMap.add_apply,map_sum,map_sum]
  congr 1
  · exact sum_congr rfl fun i _ => legOp_colMat M d _ r _
  · refine sum_congr rfl fun i _ => ?_
    have := congrArg (fun T : Ten J j →L[ℝ] Ten J j => T (legOp (colMat d (a i)) l (wP d a r l Y i)))
      (legOp_comm (colMat d (a i)) M h)
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [← this,legOp_colMat]

/-! ### Reading the insertions, the pointwise bound -/

variable {ι Λ : Type*} [Fintype ι] [Fintype Λ]

/-- **(ii) for a pair `p` meeting the slots, two column families.** -/
theorem read_ins2 (hs : Injective s) (d : J) (F : Matrix J J ℝ) (c : Fin 3 → ι → J → ℝ) (e0 e1 : Λ → J → ℝ)
    (w : Λ → Ten J j) {κ β L βe : ℝ}
    (hκ0 : ∀ k i l,|e0 l ⬝ᵥ F.transpose.mulVec (c k i)| ≤ κ)
    (hκ1 : ∀ k i l,|e1 l ⬝ᵥ F.transpose.mulVec (c k i)| ≤ κ)
    (hb : ∀ k,∀ v : J → ℝ,∑ i,(v ⬝ᵥ F.transpose.mulVec (c k i))^2 ≤ β*(v ⬝ᵥ v))
    (hL1 : 1 ≤ L) (hl : ∀ k i,F.transpose.mulVec (c k i) ⬝ᵥ F.transpose.mulVec (c k i) ≤ L)
    (hβe : 0 ≤ βe) (hbe0 : ∀ v : J → ℝ,∑ l,(v ⬝ᵥ e0 l)^2 ≤ βe*(v ⬝ᵥ v))
    (hbe1 : ∀ v : J → ℝ,∑ l,(v ⬝ᵥ e1 l)^2 ≤ βe*(v ⬝ᵥ v)) (hβ : 0 ≤ β)
    {p : Fin j × Fin j} (hp : p.1 ≠ p.2) (hm : p.1 ∈ slotSet s ∨ p.2 ∈ slotSet s) :
    ∑ q : ι × (Rest s → J),read3 s hs c
        (u3 s F (∑ l,legOp (colMat d (e0 l)) p.1 (legOp (colMat d (e1 l)) p.2 (w l)))) q^2 ≤
      βe*κ^2*(β*L^2)*∑ l,‖w l‖^2 := by
  have hW : 0 ≤ ∑ l,‖w l‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  by_cases h1 : p.1 ∈ slotSet s
  · obtain ⟨k,-,hk⟩ := mem_image.mp h1
    by_cases h2 : p.2 ∈ slotSet s
    · obtain ⟨k',-,hk'⟩ := mem_image.mp h2
      have hkk : k ≠ k' := fun e => hp (by rw [← hk,← hk',e])
      rw [← hk,← hk']
      refine (gr_read_two_gd s hs d hkk F c e0 e1 w hβe (by linarith) (hκ0 k) hbe1 hl hb).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hW
      have hL2 : L ≤ L^2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hL2 (mul_nonneg (mul_nonneg (sq_nonneg κ) hβe) hβ)
      nlinarith
    · have hu : p.2 ∉ Set.range s := fun ⟨k',hk'⟩ => h2 (mem_image.mpr ⟨k',mem_univ _,hk'⟩)
      rw [← hk]
      exact gr_read_two_gb s hs d k hu F c e0 e1 w (hκ0 k) hb hL1 hl hβe hbe1
  · obtain ⟨k,-,hk⟩ := mem_image.mp (hm.resolve_left h1)
    have hu : p.1 ∉ Set.range s := fun ⟨k',hk'⟩ => h1 (mem_image.mpr ⟨k',mem_univ _,hk'⟩)
    have e : ∑ l,legOp (colMat d (e0 l)) p.1 (legOp (colMat d (e1 l)) p.2 (w l))=
        ∑ l,legOp (colMat d (e1 l)) p.2 (legOp (colMat d (e0 l)) p.1 (w l)) := by
      refine sum_congr rfl fun l _ => ?_
      have := congrArg (fun T : Ten J j →L[ℝ] Ten J j => T (w l)) (legOp_comm (colMat d (e0 l)) (colMat d (e1 l)) hp)
      simpa only [ContinuousLinearMap.comp_apply] using this
    rw [e,← hk]
    exact gr_read_two_gb s hs d k hu F c e1 e0 w (hκ1 k) hb hL1 hl hβe hbe0

/-- **The reading of `V^{(J)}(t)^*(𝖡^*-𝖡^{(J)*})`**, pointwise in time. -/
theorem read_diff_adj (hs : Injective s) (hsL : slotSet s ⊆ L) (hS : S ⊆ pairs j) (d : J) (c : Fin 3 → ι → J → ℝ) (t : ℝ)
    {κ β Lc βe La : ℝ}
    (hκa : ∀ k i l,|a l ⬝ᵥ (flowMat A.transpose t).transpose.mulVec (c k i)| ≤ κ)
    (hκt : ∀ k i l,|A.transpose.mulVec (a l) ⬝ᵥ (flowMat A.transpose t).transpose.mulVec (c k i)| ≤ κ)
    (hb : ∀ k,∀ v : J → ℝ,∑ i,(v ⬝ᵥ (flowMat A.transpose t).transpose.mulVec (c k i))^2 ≤ β*(v ⬝ᵥ v))
    (hL1 : 1 ≤ Lc)
    (hl : ∀ k i,(flowMat A.transpose t).transpose.mulVec (c k i) ⬝ᵥ (flowMat A.transpose t).transpose.mulVec (c k i) ≤ Lc)
    (hβe : 0 ≤ βe) (hbea : ∀ v : J → ℝ,∑ i,(v ⬝ᵥ a i)^2 ≤ βe*(v ⬝ᵥ v))
    (hbet : ∀ v : J → ℝ,∑ i,(v ⬝ᵥ A.transpose.mulVec (a i))^2 ≤ βe*(v ⬝ᵥ v)) (hβ : 0 ≤ β) (hLa : 0 ≤ La)
    (hal : ∀ i,a i ⬝ᵥ a i ≤ La) (K : Ten J j) :
    ‖readL s hs c (NormedSpace.exp (t • tRef a L S A ε s) ((tOpLS a L S A ε-tRef a L S A ε s) K))‖ ≤
      ‖NormedSpace.exp (t • tRest a L S A ε s)‖*
        (|ε*3| *(S \ offS S s).card*(2*Real.sqrt (βe*κ^2*(β*Lc^2)*(La*βe))))*‖K‖ := by
  set F := flowMat A.transpose t
  set T : Ten J j →L[ℝ] EuclideanSpace ℝ (ι × (Rest s → J)) :=
    (readL s hs c).comp ((legOp F (s 0)).comp ((legOp F (s 1)).comp (legOp F (s 2))))
  set Kp := βe*κ^2*(β*Lc^2)*(La*βe)
  have hKp : 0 ≤ Kp := by positivity
  have h1 : ‖readL s hs c (NormedSpace.exp (t • tRef a L S A ε s) ((tOpLS a L S A ε-tRef a L S A ε s) K))‖ ≤
      ‖NormedSpace.exp (t • tRest a L S A ε s)‖*‖T ((tOpLS a L S A ε-tRef a L S A ε s) K)‖ := by
    have := read3_tRef a L S A ε s hs hsL d c t ((tOpLS a L S A ε-tRef a L S A ε s) K)
    rw [← norm_readL_sq,← norm_readL_sq,← mul_pow] at this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp this
  rw [mul_assoc]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hw := pair_w_le (j:=j) d a hLa hbea hal
  have hone : ∀ p ∈ S \ offS S s,∀ e0 e1 : I → J → ℝ,
      (∀ k i l,|e0 l ⬝ᵥ F.transpose.mulVec (c k i)| ≤ κ) → (∀ k i l,|e1 l ⬝ᵥ F.transpose.mulVec (c k i)| ≤ κ) →
      (∀ v : J → ℝ,∑ l,(v ⬝ᵥ e0 l)^2 ≤ βe*(v ⬝ᵥ v)) → (∀ v : J → ℝ,∑ l,(v ⬝ᵥ e1 l)^2 ≤ βe*(v ⬝ᵥ v)) →
      ‖T (∑ l,legOp (colMat d (e0 l)) p.1 (legOp (colMat d (e1 l)) p.2 (wP d a p.1 p.2 K l)))‖ ≤
        Real.sqrt Kp*‖K‖ := by
    intro p hp e0 e1 h0 h1' b0 b1
    have hr := read_ins2 s hs d F c e0 e1 (wP d a p.1 p.2 K) h0 h1' hb hL1 hl hβe b0 b1 hβ
      (pairs_ne (hS (mem_sdiff.mp hp).1)) (tmeets_of_mem S s hp)
    have e : T (∑ l,legOp (colMat d (e0 l)) p.1 (legOp (colMat d (e1 l)) p.2 (wP d a p.1 p.2 K l)))=
        readL s hs c (u3 s F (∑ l,legOp (colMat d (e0 l)) p.1 (legOp (colMat d (e1 l)) p.2 (wP d a p.1 p.2 K l)))) := rfl
    rw [e,← Real.sqrt_sq (norm_nonneg _),norm_readL_sq,← Real.sqrt_sq (norm_nonneg K),← Real.sqrt_mul hKp]
    refine Real.sqrt_le_sqrt (hr.trans ?_)
    simp only [Kp,mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg Lc)) hβ) (sq_nonneg κ)) hβe
    simpa only [mul_assoc] using hw p.1 p.2 K
  have hp : ∀ p ∈ S \ offS S s,‖T ((legOp A.transpose p.1+legOp A.transpose p.2).comp (pairD a p.1 p.2) K)‖ ≤
      2*Real.sqrt Kp*‖K‖ := by
    intro p hp
    have e' : ((legOp A.transpose p.1+legOp A.transpose p.2).comp (pairD a p.1 p.2)) K=_ :=
      (ContinuousLinearMap.comp_apply _ _ _).trans (tpair_insert a d A.transpose (pairs_ne (hS (mem_sdiff.mp hp).1)) K)
    rw [e',map_add]
    refine (norm_add_le _ _).trans ?_
    have := hone p hp (fun i => A.transpose.mulVec (a i)) a hκt hκa hbet hbea
    have := hone p hp a (fun i => A.transpose.mulVec (a i)) hκa hκt hbea hbet
    linarith
  rw [tgen_diff,ContinuousLinearMap.smul_apply,map_smul,norm_smul,ContinuousLinearMap.sum_apply,map_sum,
    Real.norm_eq_abs]
  calc |ε*3| *‖∑ p ∈ S \ offS S s,T ((legOp A.transpose p.1+legOp A.transpose p.2).comp (pairD a p.1 p.2) K)‖
      ≤ |ε*3| *∑ p ∈ S \ offS S s,2*Real.sqrt Kp*‖K‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hp)) (abs_nonneg _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end SlabHeat3D.Tensor
