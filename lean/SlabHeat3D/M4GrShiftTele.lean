import SlabHeat3D.M4GrShiftProp
import SlabHeat3D.M4GrP

/-!
# M4, le:gr-shift, second bound: (gr-P) against its periodic counterpart

growing.tex, le:gr-shift: "replace (gr-P) factor by factor by periodic
propagation ... the remaining columns are summed with Lemma gr-layer and the
contractivity of both propagations. The other factors are contractions
commuting with the layer projection."

`𝒫_j^{per}` is (gr-P) with `U(t)` replaced by the bare periodic `P(t)=e^{tJ}`.
Each expanded term is a product of `j` one-leg factors; telescoping replaces one
factor at a time (`list_tele`). The replaced factor is paid by `leg_compare`
on the tensor to its right; that tensor's face-layer norms on the replaced leg
are those of `Z`, because the factors to the right act on other legs and are
contractions (`layer_through`). Result: for every depth `R`,
`‖𝒫_jZ-𝒫_j^{per}Z‖≤j²(∑|a|)[(3ε/(2ν³)+Qe^{2κH-τR})2H‖Z‖+2(2R+2)m]`, with
`m=sup_{i,l}‖E_{i,l}Z‖`.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin
noncomputable section
set_option backward.isDefEq.respectTransparency false

section generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Telescoping a product of operators.** -/
theorem list_tele {α : Type*} (f g : α → E →L[ℝ] E) (hf : ∀ a,‖f a‖ ≤ 1) (B : α → ℝ) (Z : E) :
    ∀ L : List α,(∀ a L',a :: L' <:+ L → ‖(f a-g a) ((L'.map g).prod Z)‖ ≤ B a) →
      ‖(L.map f).prod Z-(L.map g).prod Z‖ ≤ (L.map B).sum := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons a L ih =>
    intro hB
    have h1 := hB a L (List.suffix_refl _)
    have h2 := ih fun b L' hs => hB b L' (hs.trans (List.suffix_cons a L))
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ContinuousLinearMap.mul_apply]
    have e : f a ((L.map f).prod Z)-g a ((L.map g).prod Z)=
        f a ((L.map f).prod Z-(L.map g).prod Z)+(f a-g a) ((L.map g).prod Z) := by
      simp only [map_sub,ContinuousLinearMap.sub_apply]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h3 : ‖f a ((L.map f).prod Z-(L.map g).prod Z)‖ ≤ ‖(L.map f).prod Z-(L.map g).prod Z‖ :=
      ((f a).le_opNorm _).trans (by have := hf a; nlinarith [norm_nonneg ((L.map f).prod Z-(L.map g).prod Z)])
    linarith

theorem list_prod_norm_le_one {α : Type*} (g : α → E →L[ℝ] E) (hg : ∀ a,‖g a‖ ≤ 1) (L : List α) :
    ‖(L.map g).prod‖ ≤ 1 := by
  induction L with
  | nil => simp only [List.map_nil,List.prod_nil]; exact ContinuousLinearMap.norm_id_le
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [hg a,norm_nonneg (g a)])

end generic

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The periodic leg matrices of one expanded term. -/
def termMatPer (ν H τ : ℝ) (z : ℤ × ℤ) {j : ℕ} (i l : Fin j) : Matrix J J ℝ :=
  if l=i then tShift z*perMat ν n M (H+τ) else perMat ν n M H

def termOpPer (ν H τ : ℝ) (z : ℤ × ℤ) {j : ℕ} (i : Fin j) : Ten J j →L[ℝ] Ten J j :=
  ((List.finRange j).map fun l => legOp (termMatPer (n:=n) (M:=M) ν H τ z i l) l).prod

/-- **(gr-P) with periodic propagation.** -/
def grPper {ι : Type*} [Fintype ι] (ν H : ℝ) (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (j : ℕ) : Ten J j →L[ℝ] Ten J j :=
  ∑ i : Fin j,∑ ν' : ι,a ν' • termOpPer (n:=n) (M:=M) ν H (τ ν') (z ν') i

theorem legOp_contract {A : Matrix J J ℝ} (hA : ∀ v : J → ℝ,en (A *ᵥ v) ≤ en v) {j : ℕ} (r : Fin j) :
    ‖legOp A r‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun K => ?_
  have := norm_legOp_le A r zero_le_one (fun v => by
    have h := hA v
    have e1 : en (A *ᵥ v)^2=∑ c,(∑ s,A c s*v s)^2 := by rw [en_sq]; simp [dotProduct,mulVec,sq]
    have e2 : en v^2=∑ c,v c^2 := by rw [en_sq]; simp [dotProduct,sq]
    rw [one_pow,one_mul,← e1,← e2]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2) K
  simpa using this

theorem oneLeg_contract {U : Matrix I I ℝ} (hu : Uᵀ=U) {t : ℝ} (ht : 0 ≤ t) {j : ℕ} (r : Fin j) :
    ‖legOp (oneLegMat U t) r‖ ≤ 1 :=
  legOp_contract (fun v => by rw [← oneLeg_mulVec]; exact en_mflow_le _ _ (drift_dissip hu) fric_nonneg ht v) r

theorem per_leg_contract {ν : ℝ} (hν : 0<ν) (t : ℝ) {j : ℕ} (r : Fin j) :
    ‖legOp (perMat ν n M t) r‖ ≤ 1 :=
  legOp_contract (fun v => by rw [← per_mulVec]; exact per_contract hν t v) r

theorem termMat_contract {U : Matrix I I ℝ} (hu : Uᵀ=U) {H τ : ℝ} (hH : 0 ≤ H) (hτ : 0 ≤ H+τ) (z : ℤ × ℤ)
    {j : ℕ} (i l : Fin j) : ‖legOp (termMat U H τ z i l) l‖ ≤ 1 := by
  unfold termMat
  split_ifs
  · rw [← legOp_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      nlinarith [legOp_tShift (n:=n) (M:=M) z l,oneLeg_contract hu hτ l,norm_nonneg (legOp (tShift (n:=n) (M:=M) z) l),
        norm_nonneg (legOp (oneLegMat U (H+τ)) l)])
  · exact oneLeg_contract hu hH l

theorem termMatPer_contract {ν : ℝ} (hν : 0<ν) (H τ : ℝ) (z : ℤ × ℤ) {j : ℕ} (i l : Fin j) :
    ‖legOp (termMatPer (n:=n) (M:=M) ν H τ z i l) l‖ ≤ 1 := by
  unfold termMatPer
  split_ifs
  · rw [← legOp_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      nlinarith [legOp_tShift (n:=n) (M:=M) z l,per_leg_contract (n:=n) (M:=M) hν (H+τ) l,
        norm_nonneg (legOp (tShift (n:=n) (M:=M) z) l),norm_nonneg (legOp (perMat ν n M (H+τ)) l)])
  · exact per_leg_contract hν H l

theorem legOp_sub' (A B : Matrix J J ℝ) {j : ℕ} (r : Fin j) : legOp (A-B) r=legOp A r-legOp B r := by
  rw [sub_eq_add_neg,legOp_add,show -B=(-1:ℝ) • B by simp,legOp_smul]
  ext W x; simp [sub_eq_add_neg]

/-- **A layer projection passes through factors on other legs.** -/
theorem layer_through {ν : ℝ} (hν : 0<ν) (H τ : ℝ) (z : ℤ × ℤ) {j : ℕ} (i k : Fin j) (L' : List (Fin j))
    (hk : k ∉ L') (l : Fin (n+1)) (Z : Ten J j) :
    ‖legOp (layerP (M:=M) l) k ((L'.map fun l' => legOp (termMatPer (n:=n) (M:=M) ν H τ z i l') l').prod Z)‖ ≤
      ‖legOp (layerP (M:=M) l) k Z‖ := by
  have hc : Commute (legOp (layerP (M:=M) l) k) ((L'.map fun l' => legOp (termMatPer (n:=n) (M:=M) ν H τ z i l') l').prod) := by
    refine Commute.list_prod_right _ _ fun x hx => ?_
    obtain ⟨l',hl',rfl⟩ := List.mem_map.mp hx
    have : k ≠ l' := fun e => hk (e ▸ hl')
    exact legOp_comm _ _ this
  rw [← ContinuousLinearMap.mul_apply,hc.eq,ContinuousLinearMap.mul_apply]
  refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  have := list_prod_norm_le_one (fun l' => legOp (termMatPer (n:=n) (M:=M) ν H τ z i l') l')
    (fun l' => termMatPer_contract hν H τ z i l') L'
  nlinarith [norm_nonneg (legOp (layerP (M:=M) l) k Z)]

theorem tail_norm {ν : ℝ} (hν : 0<ν) (H τ : ℝ) (z : ℤ × ℤ) {j : ℕ} (i : Fin j) (L' : List (Fin j)) (Z : Ten J j) :
    ‖(L'.map fun l' => legOp (termMatPer (n:=n) (M:=M) ν H τ z i l') l').prod Z‖ ≤ ‖Z‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have := list_prod_norm_le_one (fun l' => legOp (termMatPer (n:=n) (M:=M) ν H τ z i l') l')
    (fun l' => termMatPer_contract hν H τ z i l') L'
  nlinarith [norm_nonneg Z]

theorem sum_near_le {j : ℕ} (k : Fin j) (R : ℕ) (Z : Ten J j) {m : ℝ}
    (hm : ∀ k l,‖legOp (layerP (M:=M) l) k Z‖ ≤ m) :
    ∑ l ∈ nearSet (n:=n) R,2*‖legOp (layerP (M:=M) l) k Z‖ ≤ 2*(2*R+2)*m := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm k 0)
  calc ∑ l ∈ nearSet (n:=n) R,2*‖legOp (layerP (M:=M) l) k Z‖ ≤ ∑ l ∈ nearSet (n:=n) R,2*m :=
        sum_le_sum fun l _ => by linarith [hm k l]
    _ = (nearSet (n:=n) R).card*(2*m) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2*R+2)*(2*m) := mul_le_mul_of_nonneg_right (by exact_mod_cast nearSet_card R) (by positivity)
    _ = _ := by ring

/-- **le:gr-shift: (gr-P) against periodic (gr-P).** -/
theorem grP_per_compare {ν : ℝ} (hν : 0<ν) :
    ∃ κ τ Q : ℝ,0 ≤ κ ∧ 0<τ ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4)
      {ι : Type} [Fintype ι] (a τ' : ι → ℝ) (z : ι → ℤ × ℤ) {H : ℝ},0 ≤ H → (∀ i,|τ' i| ≤ H) →
      ∀ (R j : ℕ) (Z : Ten (SlabCoord (Site n M)) j) {m : ℝ},(∀ k l,‖legOp (layerP (M:=M) l) k Z‖ ≤ m) →
      ‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ' z j Z-grPper (n:=n) (M:=M) ν H a τ' z j Z‖ ≤
        j*(∑ i,|a i|)*(j*((rootShiftC ν ε+Q*Real.exp (2*H*κ)*Real.exp (-τ*R))*(2*H)*‖Z‖+2*(2*R+2)*m)) := by
  obtain ⟨κ,τ,Q,hκ,hτ,hQ,hc⟩ := leg_compare hν
  refine ⟨κ,τ,Q,hκ,hτ,hQ,?_⟩
  intro n M _ ε hε hs ι _ a τ' z H hH hτ' R j Z m hm
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  have hu := hroot_symm (n:=n) (M:=M) hν zero_le_one hε hs
  have hr0 : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  obtain ⟨Bd,hBdd⟩ : ∃ B : ℝ,B=(rootShiftC ν ε+Q*Real.exp (2*H*κ)*Real.exp (-τ*R))*(2*H)*‖Z‖+2*(2*R+2)*m :=
    ⟨_,rfl⟩
  rw [← hBdd]
  -- the cost of a factor at time `t∈[0,2H]`
  have fac : ∀ {t : ℝ},0 ≤ t → t ≤ 2*H → ∀ (k : Fin j) (W : Ten (SlabCoord (Site n M)) j),‖W‖ ≤ ‖Z‖ →
      (∀ l,‖legOp (layerP (M:=M) l) k W‖ ≤ ‖legOp (layerP (M:=M) l) k Z‖) →
      ‖legOp (oneLegMat U t-perMat ν n M t) k W‖ ≤ Bd := by
    intro t ht0 ht2 k W hW hl
    refine (hc n M hε hs ht0 R k W).trans ?_
    have e1 : Real.exp (t*κ) ≤ Real.exp (2*H*κ) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht2 hκ)
    have c1 : 0 ≤ rootShiftC ν ε+Q*Real.exp (t*κ)*Real.exp (-τ*R) := by positivity
    have c2 : (rootShiftC ν ε+Q*Real.exp (t*κ)*Real.exp (-τ*R))*t*‖W‖ ≤
        (rootShiftC ν ε+Q*Real.exp (2*H*κ)*Real.exp (-τ*R))*(2*H)*‖Z‖ := by
      have q1 : Q*Real.exp (t*κ)*Real.exp (-τ*R) ≤ Q*Real.exp (2*H*κ)*Real.exp (-τ*R) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hQ) (Real.exp_pos _).le
      have q2 : rootShiftC ν ε+Q*Real.exp (t*κ)*Real.exp (-τ*R) ≤ rootShiftC ν ε+Q*Real.exp (2*H*κ)*Real.exp (-τ*R) := by
        linarith
      exact mul_le_mul (mul_le_mul q2 ht2 ht0 (by linarith)) hW (norm_nonneg _) (by
        have : 0 ≤ rootShiftC ν ε+Q*Real.exp (2*H*κ)*Real.exp (-τ*R) := by positivity
        positivity)
    have c3 : ∑ l ∈ nearSet (n:=n) R,2*‖legOp (layerP (M:=M) l) k W‖ ≤ 2*(2*R+2)*m :=
      (sum_le_sum fun l _ => by linarith [hl l]).trans (sum_near_le k R Z hm)
    rw [hBdd]; linarith
  -- one expanded term
  have term : ∀ (i : Fin j) (ν' : ι),‖termOp U H (τ' ν') (z ν') i Z-termOpPer (n:=n) (M:=M) ν H (τ' ν') (z ν') i Z‖ ≤
      j*Bd := by
    intro i ν'
    have ht := hτ' ν'
    rw [abs_le] at ht
    have tele := list_tele (fun l => legOp (termMat U H (τ' ν') (z ν') i l) l)
      (fun l => legOp (termMatPer (n:=n) (M:=M) ν H (τ' ν') (z ν') i l) l)
      (fun l => termMat_contract hu hH (by linarith) (z ν') i l) (fun _ => Bd) Z (List.finRange j) (by
        intro k L' hs
        have nd : (k :: L').Nodup := (List.nodup_finRange j).sublist hs.sublist
        have hk : k ∉ L' := (List.nodup_cons.mp nd).1
        set W := (L'.map fun l' => legOp (termMatPer (n:=n) (M:=M) ν H (τ' ν') (z ν') i l') l').prod Z
        have hW := tail_norm hν H (τ' ν') (z ν') i L' Z
        have hl := fun l => layer_through hν H (τ' ν') (z ν') i k L' hk l Z
        show ‖(legOp (termMat U H (τ' ν') (z ν') i k) k-legOp (termMatPer (n:=n) (M:=M) ν H (τ' ν') (z ν') i k) k) W‖ ≤ Bd
        rw [← legOp_sub']
        simp only [termMat,termMatPer]
        split_ifs with hki
        · rw [← mul_sub,← legOp_mul,ContinuousLinearMap.comp_apply]
          have f := fac (t:=H+τ' ν') (by linarith) (by linarith) k W hW hl
          have s1 := legOp_tShift (n:=n) (M:=M) (z ν') k
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by
            nlinarith [norm_nonneg (legOp (oneLegMat U (H+τ' ν')-perMat ν n M (H+τ' ν')) k W)])
        · exact fac (t:=H) hH (by linarith) k W hW hl)
    unfold termOp termOpPer
    refine tele.trans (le_of_eq ?_)
    simp
  -- the sum
  unfold grP grPper
  rw [ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin j,‖(∑ ν',a ν' • termOp U H (τ' ν') (z ν') i) Z-(∑ ν',a ν' • termOpPer (n:=n) (M:=M) ν H (τ' ν') (z ν') i) Z‖
      ≤ ∑ i : Fin j,∑ ν',abs (a ν')*(j*Bd) := by
        refine sum_le_sum fun i _ => ?_
        rw [ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply,← sum_sub_distrib]
        refine (norm_sum_le _ _).trans (sum_le_sum fun ν' _ => ?_)
        rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,← smul_sub,norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (term i ν') (abs_nonneg _)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul]; ring

end

end SlabHeat3D
