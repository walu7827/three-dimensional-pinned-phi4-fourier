import SlabHeat3D.M4GrVSub
import SlabHeat3D.M4ReadOneTen

/-!
# M4: the propagation `V^{(I)}` with three free marked legs

growing.tex, before Lemma le:gr-read: "Let `V^{(I)}(t)=U_I(t)^{⊗3}⊗V_{j-3}(t)`,
where only the three marked legs are free". Its generator `𝖡^{(I)}` is
`𝖢_j+ε𝖯` with the marked pairs not meeting `I` (proof of le:gr-read (iii):
"The difference of generators contains only pairs meeting `I`"). It splits
as `𝖡_U+𝖡_rest`, the one-leg terms on the three marked slots and the rest,
which commute, so `V^{(I)}(t)=e^{t𝖡_rest}U(t)^{⊗3}`:

* `exp_legOp` — `e^{t(A)_r}=(e^{tA})_r` on tensors;
* `bI_split`, `bU_comm_rest` — `𝖡^{(I)}=𝖡_U+𝖡_rest` with commuting parts;
* `vI_factor` — `e^{t𝖡^{(I)}}=e^{t𝖡_rest}∘U(t)_{s_0}U(t)_{s_1}U(t)_{s_2}`;
* `rest_comm_slot` — `e^{t𝖡_rest}` commutes with every one-leg operator on a
  marked slot, so it passes through the reading with its norm (`read3_comm`).
-/

namespace SlabHeat3D.Tensor
open Function Finset FiniteMin

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

/-- One-leg action of a linear map on leg `r`, as a ring homomorphism. -/
noncomputable def legHom (r : Fin j) : ((J → ℝ) →L[ℝ] (J → ℝ)) →+* (Ten J j →L[ℝ] Ten J j) where
  toFun T := legOp (LinearMap.toMatrix' (T : (J → ℝ) →ₗ[ℝ] (J → ℝ))) r
  map_one' := by
    rw [ContinuousLinearMap.coe_one,LinearMap.toMatrix'_one,legOp_one]
  map_mul' S T := by
    rw [ContinuousLinearMap.coe_mul,LinearMap.toMatrix'_mul,← legOp_mul]; rfl
  map_zero' := by
    rw [ContinuousLinearMap.coe_zero,map_zero,← zero_smul ℝ (0 : Matrix J J ℝ),legOp_smul]
    exact zero_smul ℝ (legOp (0 : Matrix J J ℝ) r)
  map_add' S T := by
    rw [ContinuousLinearMap.coe_add,map_add,legOp_add]

/-- `legHom` as a linear map, for continuity. -/
noncomputable def legLin (r : Fin j) : ((J → ℝ) →L[ℝ] (J → ℝ)) →ₗ[ℝ] (Ten J j →L[ℝ] Ten J j) where
  toFun := legHom r
  map_add' := map_add _
  map_smul' c T := by
    change legOp _ r=c • legOp _ r
    rw [ContinuousLinearMap.coe_smul,map_smul,legOp_smul]

theorem legHom_continuous (r : Fin j) : Continuous (legHom (J:=J) r) :=
  (legLin (J:=J) r).continuous_of_finiteDimensional

/-- **`e^{t(A)_r}=(e^{tA})_r`**. -/
theorem exp_legOp (A : Matrix J J ℝ) (r : Fin j) (t : ℝ) :
    NormedSpace.exp (t • legOp A r)=legOp (flowMat A t) r := by
  let +nondep : NormedAlgebra ℚ ((J → ℝ) →L[ℝ] (J → ℝ)) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Ten J j →L[ℝ] Ten J j) := .restrictScalars ℚ ℝ _
  have h := NormedSpace.map_exp (legHom (J:=J) r) (legHom_continuous r) (t • A.mulVecLin.toContinuousLinearMap)
  have e1 : legHom r (t • A.mulVecLin.toContinuousLinearMap)=t • legOp A r := by
    change legOp _ r=_
    rw [ContinuousLinearMap.coe_smul,map_smul,legOp_smul]
    congr 2
    exact LinearMap.toMatrix'_toLin' A
  have e2 : legHom r (NormedSpace.exp (t • A.mulVecLin.toContinuousLinearMap))=legOp (flowMat A t) r := by
    change legOp _ r=_
    congr 1
  rw [← e1,← h,e2]

/-! ### The generator of `V^{(I)}` and its two parts -/

theorem commute_smul_right {X Y : Ten J j →L[ℝ] Ten J j} (h : Commute X Y) (c : ℝ) : Commute X (c • Y) := by
  change X.comp (c • Y)=(c • Y).comp X
  rw [ContinuousLinearMap.comp_smul,ContinuousLinearMap.smul_comp]
  exact congrArg (c • ·) h.eq

theorem commute_smul_left {X Y : Ten J j →L[ℝ] Ten J j} (h : Commute X Y) (c : ℝ) : Commute (c • X) Y :=
  (commute_smul_right h.symm c).symm

theorem legOp_commute (M N : Matrix J J ℝ) {r l : Fin j} (h : r ≠ l) : Commute (legOp M r) (legOp N l) :=
  legOp_comm M N h

variable (s : Fin 3 → Fin j)

/-- The marked slots. -/
def slotSet : Finset (Fin j) := univ.image s

/-- The remaining legs. -/
def restSet : Finset (Fin j) := univ \ slotSet s

/-- The marked pairs not meeting the slots. -/
def offPairs : Finset (Fin j × Fin j) := (pairs j).filter fun p => p.1 ∉ slotSet s ∧ p.2 ∉ slotSet s

theorem offPairs_sub : offPairs s ⊆ pairs j := filter_subset _ _

theorem offPairs_rest : ∀ p ∈ offPairs s,p.1 ∈ restSet s ∧ p.2 ∈ restSet s := by
  intro p hp
  have h := (mem_filter.mp hp).2
  exact ⟨mem_sdiff.mpr ⟨mem_univ _,h.1⟩,mem_sdiff.mpr ⟨mem_univ _,h.2⟩⟩

theorem offPairs_univ : ∀ p ∈ offPairs s,p.1 ∈ (univ : Finset (Fin j)) ∧ p.2 ∈ (univ : Finset (Fin j)) :=
  fun _ _ => ⟨mem_univ _,mem_univ _⟩

variable {I : Type*} [Fintype I] (a : I → J → ℝ) (A : Matrix J J ℝ) (ε : ℝ)

/-- `𝖡^{(I)}`: all one-leg terms, the pairs not meeting `I`. -/
noncomputable def bI : Ten J j →L[ℝ] Ten J j := bOpLS a univ (offPairs s) A ε

/-- The part of `𝖡^{(I)}` on the unread legs (the generator of `V_{j-3}`). -/
noncomputable def bRest : Ten J j →L[ℝ] Ten J j := bOpLS a (restSet s) (offPairs s) A ε

theorem bI_split : bI s a A ε=cSumL (slotSet s) A+bRest s a A ε := by
  simp only [bI,bRest,bOpLS,cSumL]
  rw [← add_assoc,← Finset.sum_sdiff (subset_univ (slotSet s)),add_comm (∑ x ∈ univ \ slotSet s,_)]
  rfl

variable {s} in
/-- `𝖡_rest` commutes with every one-leg operator on a marked slot. -/
theorem rest_comm_slot {r : Fin j} (hr : r ∈ slotSet s) (M : Matrix J J ℝ) :
    Commute (legOp M r) (bRest s a A ε) := by
  have hl : ∀ l ∈ restSet s,r ≠ l := fun l hl e => (mem_sdiff.mp hl).2 (e ▸ hr)
  have hp : ∀ p ∈ offPairs s,p.1 ≠ r ∧ p.2 ≠ r := fun p hp =>
    ⟨fun e => (mem_filter.mp hp).2.1 (e ▸ hr),fun e => (mem_filter.mp hp).2.2 (e ▸ hr)⟩
  have c1 : ∀ l ∈ restSet s,Commute (legOp M r) (legOp A l) := fun l hl' => legOp_commute M A (hl l hl')
  have c2 : ∀ p ∈ offPairs s,Commute (legOp M r) (pairD a p.1 p.2) := by
    intro p hp'
    ext K : 1
    exact (pairD_comm_leg a M (hp p hp').1 (hp p hp').2 K).symm
  have c3 : ∀ p ∈ offPairs s,Commute (legOp M r) ((pairD a p.1 p.2).comp (legOp A p.1+legOp A p.2)) := by
    intro p hp'
    exact (c2 p hp').mul_right ((legOp_commute M A (hp p hp').1.symm).add_right (legOp_commute M A (hp p hp').2.symm))
  simp only [bRest,bOpLS,cSumL,pOpS]
  exact (Commute.sum_right _ _ _ c1).add_right (commute_smul_right (commute_smul_right (Commute.sum_right _ _ _ c3) 3) ε)

/-- The one-leg terms on the marked slots are the three slots' terms. -/
theorem cSum_slots (hs : Injective s) : cSumL (slotSet s) A=legOp A (s 0)+legOp A (s 1)+legOp A (s 2) := by
  rw [cSumL,slotSet,Finset.sum_image fun x _ y _ h => hs h,Fin.sum_univ_three]

/-- **`V^{(I)}(t)=e^{t𝖡_rest}U(t)^{⊗3}`**, with `U(t)` the propagation on the three marked slots. -/
theorem vI_factor (hs : Injective s) (t : ℝ) :
    NormedSpace.exp (t • bI s a A ε)=NormedSpace.exp (t • bRest s a A ε) *
      (legOp (flowMat A t) (s 0) * legOp (flowMat A t) (s 1) * legOp (flowMat A t) (s 2)) := by
  let +nondep : NormedAlgebra ℚ (Ten J j →L[ℝ] Ten J j) := .restrictScalars ℚ ℝ _
  have hU : ∀ k,Commute (t • legOp A (s k)) (t • bRest s a A ε) := fun k =>
    commute_smul_right (commute_smul_left (rest_comm_slot a A ε (mem_image_of_mem s (mem_univ k)) A) t) t
  have h01 : Commute (t • legOp A (s 0)) (t • legOp A (s 1)) :=
    commute_smul_right (commute_smul_left (legOp_commute A A (hs.ne (show (0:Fin 3) ≠ 1 by decide))) t) t
  have h02 : Commute (t • legOp A (s 0)) (t • legOp A (s 2)) :=
    commute_smul_right (commute_smul_left (legOp_commute A A (hs.ne (show (0:Fin 3) ≠ 2 by decide))) t) t
  have h12 : Commute (t • legOp A (s 1)) (t • legOp A (s 2)) :=
    commute_smul_right (commute_smul_left (legOp_commute A A (hs.ne (show (1:Fin 3) ≠ 2 by decide))) t) t
  rw [bI_split,cSum_slots s A hs,smul_add,smul_add,smul_add,add_comm,
    NormedSpace.exp_add_of_commute (((hU 0).add_left (hU 1)).add_left (hU 2)).symm,
    NormedSpace.exp_add_of_commute (h02.add_left h12),NormedSpace.exp_add_of_commute h01,
    exp_legOp,exp_legOp,exp_legOp]

/-- `e^{t𝖡_rest}` commutes with every one-leg operator on a marked slot. -/
theorem expRest_comm_slot (t : ℝ) (M : Matrix J J ℝ) (k : Fin 3) :
    (NormedSpace.exp (t • bRest s a A ε)).comp (legOp M (s k))=
      (legOp M (s k)).comp (NormedSpace.exp (t • bRest s a A ε)) := by
  let +nondep : NormedAlgebra ℚ (Ten J j →L[ℝ] Ten J j) := .restrictScalars ℚ ℝ _
  have h := (commute_smul_right (rest_comm_slot a A ε (mem_image_of_mem s (mem_univ k)) M) t).exp_right
  exact h.eq.symm

/-- **The reading of `V^{(I)}(t)`**: `‖D_IV^{(I)}(t)f‖≤‖e^{t𝖡_rest}‖‖D_IU(t)^{⊗3}f‖`. -/
theorem read3_vI (hs : Injective s) {ι : Type*} [Fintype ι] (d : J) (c : Fin 3 → ι → J → ℝ) (t : ℝ)
    (f : Ten J j) :
    ∑ q : ι × (Rest s → J),read3 s hs c (NormedSpace.exp (t • bI s a A ε) f) q^2 ≤
      ‖NormedSpace.exp (t • bRest s a A ε)‖^2*∑ q : ι × (Rest s → J),read3 s hs c
        (legOp (flowMat A t) (s 0) (legOp (flowMat A t) (s 1) (legOp (flowMat A t) (s 2) f))) q^2 := by
  rw [vI_factor s a A ε hs t]
  exact read3_comm s hs d c _ (fun M k => expRest_comm_slot s a A ε t M k) _

end SlabHeat3D.Tensor
