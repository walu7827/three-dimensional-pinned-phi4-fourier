import SlabHeat3D.M4TwoMeet
import SlabHeat3D.M4RiseSplit
import SlabHeat3D.M4VI

/-!
# M4: the propagation of an insertion (le:twoleg)

propagator.tex, proof of le:twoleg: "After each rise the unsymmetrized tensor contains exactly
one new group of three position legs at a common site". Propagating all legs for a time `τ`,
the inserted columns become `e^{τM}e_l` and the remaining legs propagate inside the input:
`e^{τ𝖢}E_J(e)w=E_J(e^{τM}e)(e^{τ𝖢_{J^c}}w)` (`exp_insJ`).
-/

namespace SlabHeat3D.Tensor
open Function Finset FiniteMin Matrix

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

theorem colMat_mul (M : Matrix J J ℝ) (d : J) (v : J → ℝ) : M*colMat d v=colMat d (M *ᵥ v) := by
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.mul_apply,colMat,Matrix.of_apply,Matrix.mulVec,dotProduct]
  split_ifs <;> simp

theorem legOp_colMat_comp (M : Matrix J J ℝ) (d : J) (v : J → ℝ) (r : Fin j) (K : Ten J j) :
    legOp M r (legOp (colMat d v) r K)=legOp (colMat d (M *ᵥ v)) r K := by
  rw [← ContinuousLinearMap.comp_apply,legOp_mul,colMat_mul]

/-- The legs outside the inserted slots. -/
def outJ (sJ : Fin 3 → Fin j) : Finset (Fin j) := univ.filter fun r => r ∉ Set.range sJ

omit [DecidableEq J] in
theorem cSum_split (M : Matrix J J ℝ) (sJ : Fin 3 → Fin j) (hsJ : Injective sJ) :
    cSum (j:=j) M=legOp M (sJ 0)+legOp M (sJ 1)+legOp M (sJ 2)+∑ r ∈ outJ sJ,legOp M r := by
  have hS : (univ.filter fun r => r ∈ Set.range sJ)={sJ 0,sJ 1,sJ 2} := by
    ext r
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,Set.mem_range]
    constructor
    · rintro ⟨k,rfl⟩; fin_cases k <;> simp
    · rintro (h|h|h) <;> exact ⟨_,h.symm⟩
  have n01 : sJ 0 ≠ sJ 1 := hsJ.ne (by decide)
  have n02 : sJ 0 ≠ sJ 2 := hsJ.ne (by decide)
  have n12 : sJ 1 ≠ sJ 2 := hsJ.ne (by decide)
  rw [cSum,← sum_filter_add_sum_filter_not univ (fun r => r ∈ Set.range sJ),hS,outJ]
  rw [sum_insert (by simp [n01,n02]),sum_insert (by simp [n12]),sum_singleton]
  abel

omit [Fintype J] [DecidableEq J] in
theorem comm_smul_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A B : V →L[ℝ] V}
    (h : Commute A B) (a b : ℝ) : Commute (a • A) (b • B) := by
  show (a • A)*(b • B)=(b • B)*(a • A)
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,h.eq,smul_comm]

variable {Λ : Type*} [Fintype Λ] (sJ : Fin 3 → Fin j) (hsJ : Injective sJ)

include hsJ in
/-- One-leg operators at an inserted slot act on its column. -/
theorem legOp_insJ_slot (M : Matrix J J ℝ) (d : J) (e : Fin 3 → Λ → J → ℝ) (z : Λ → Ten J j) (k : Fin 3) :
    legOp M (sJ k) (insJ sJ d e z)=insJ sJ d (fun k' l => if k'=k then M *ᵥ e k' l else e k' l) z := by
  have n01 : sJ 0 ≠ sJ 1 := hsJ.ne (by decide)
  have n02 : sJ 0 ≠ sJ 2 := hsJ.ne (by decide)
  have n12 : sJ 1 ≠ sJ 2 := hsJ.ne (by decide)
  simp only [insJ,map_sum]
  refine sum_congr rfl fun l _ => ?_
  have cm : ∀ (A B : Matrix J J ℝ) {r r' : Fin j},r ≠ r' → ∀ K : Ten J j,legOp A r (legOp B r' K)=legOp B r' (legOp A r K) :=
    fun A B r r' h K => congrArg (fun T : Ten J j →L[ℝ] Ten J j => T K) (legOp_comm A B h)
  fin_cases k
  · simp only [Fin.zero_eta,Fin.isValue,↓reduceIte,Fin.reduceEq]
    rw [cm _ _ n02,cm _ _ n01,legOp_colMat_comp]
  · simp only [Fin.mk_one,Fin.isValue,↓reduceIte,Fin.reduceEq]
    rw [cm _ _ n12,legOp_colMat_comp]
  · simp only [Fin.reduceFinMk,Fin.isValue,↓reduceIte,Fin.reduceEq]
    rw [legOp_colMat_comp]

theorem insJ_comm_out (B : Ten J j →L[ℝ] Ten J j) (hB : ∀ k (A : Matrix J J ℝ),(legOp A (sJ k)).comp B=B.comp (legOp A (sJ k)))
    (d : J) (e : Fin 3 → Λ → J → ℝ) (z : Λ → Ten J j) : B (insJ sJ d e z)=insJ sJ d e (fun l => B (z l)) := by
  simp only [insJ,map_sum]
  refine sum_congr rfl fun l _ => ?_
  have c : ∀ k (A : Matrix J J ℝ) K,B (legOp A (sJ k) K)=legOp A (sJ k) (B K) :=
    fun k A K => (congrArg (fun T : Ten J j →L[ℝ] Ten J j => T K) (hB k A)).symm
  rw [c,c,c]

include hsJ in
/-- **`e^{τ𝖢}E_J(e)w=E_J(e^{τM}e)(e^{τ𝖢_{J^c}}w)`.** -/
theorem exp_insJ (M : Matrix J J ℝ) (τ : ℝ) (d : J) (e : Fin 3 → Λ → J → ℝ) (z : Λ → Ten J j) :
    NormedSpace.exp (τ • cSum (j:=j) M) (insJ sJ d e z)=
      insJ sJ d (fun k l => flowMat M τ *ᵥ e k l)
        (fun l => NormedSpace.exp (τ • ∑ r ∈ outJ sJ,legOp M r) (z l)) := by
  let +nondep : NormedAlgebra ℚ (Ten J j →L[ℝ] Ten J j) := .restrictScalars ℚ ℝ _
  set O : Ten J j →L[ℝ] Ten J j := ∑ r ∈ outJ sJ,legOp M r
  have n01 : sJ 0 ≠ sJ 1 := hsJ.ne (by decide)
  have n02 : sJ 0 ≠ sJ 2 := hsJ.ne (by decide)
  have n12 : sJ 1 ≠ sJ 2 := hsJ.ne (by decide)
  have cO : ∀ k,Commute (legOp M (sJ k)) O := fun k => by
    refine Commute.sum_right _ _ _ fun r hr => ?_
    have : sJ k ≠ r := fun h => (mem_filter.1 hr).2 ⟨k,h⟩
    exact legOp_comm M M this
  have c01 : Commute (legOp M (sJ 0)) (legOp M (sJ 1)) := legOp_comm M M n01
  have c02 : Commute (legOp M (sJ 0)) (legOp M (sJ 2)) := legOp_comm M M n02
  have c12 : Commute (legOp M (sJ 1)) (legOp M (sJ 2)) := legOp_comm M M n12
  rw [cSum_split M sJ hsJ]
  have hsplit : τ • (legOp M (sJ 0)+legOp M (sJ 1)+legOp M (sJ 2)+O)=
      τ • legOp M (sJ 0)+(τ • legOp M (sJ 1)+(τ • legOp M (sJ 2)+τ • O)) := by
    simp only [smul_add]; abel
  rw [hsplit]
  have k2 : Commute (τ • legOp M (sJ 2)) (τ • O) := comm_smul_smul (cO 2) τ τ
  have k1 : Commute (τ • legOp M (sJ 1)) (τ • legOp M (sJ 2)+τ • O) :=
    (comm_smul_smul c12 τ τ).add_right (comm_smul_smul (cO 1) τ τ)
  have k0 : Commute (τ • legOp M (sJ 0)) (τ • legOp M (sJ 1)+(τ • legOp M (sJ 2)+τ • O)) :=
    (comm_smul_smul c01 τ τ).add_right
      ((comm_smul_smul c02 τ τ).add_right (comm_smul_smul (cO 0) τ τ))
  rw [NormedSpace.exp_add_of_commute k0,NormedSpace.exp_add_of_commute k1,NormedSpace.exp_add_of_commute k2]
  simp only [ContinuousLinearMap.mul_apply,exp_legOp]
  have hO : ∀ k (A : Matrix J J ℝ),(legOp A (sJ k)).comp (NormedSpace.exp (τ • O))=
      (NormedSpace.exp (τ • O)).comp (legOp A (sJ k)) := by
    intro k A
    refine comm_exp_smul _ _ ?_ τ
    rw [ContinuousLinearMap.comp_finset_sum,ContinuousLinearMap.finset_sum_comp]
    refine sum_congr rfl fun r hr => ?_
    have : sJ k ≠ r := fun h => (mem_filter.1 hr).2 ⟨k,h⟩
    exact legOp_comm A M this
  rw [insJ_comm_out sJ _ hO,legOp_insJ_slot sJ hsJ,legOp_insJ_slot sJ hsJ,legOp_insJ_slot sJ hsJ]
  congr 1
  funext k l
  fin_cases k <;> simp

section relabelM
variable {m : ℕ} (s : Fin m → Fin j) (hs : Injective s) (π : Equiv.Perm (Fin m))

include hs in
theorem permM_inj : Injective (s ∘ π) := Injective.comp hs π.injective

theorem mem_range_permM (r : Fin j) : r ∈ Set.range (s ∘ π) ↔ r ∈ Set.range s :=
  ⟨fun ⟨k,h⟩ => ⟨π k,h⟩,fun ⟨k,h⟩ => ⟨π.symm k,by simp [h]⟩⟩

/-- The remaining legs are the same. -/
def restPermM : RestM s ≃ RestM (s ∘ π) :=
  Equiv.subtypeEquivRight fun r => not_congr (mem_range_permM s π r).symm

theorem splitM_perm (y : Fin m → J) (ρ : RestM (s ∘ π) → J) :
    (splitM (s ∘ π) (permM_inj s hs π)).symm (y,ρ)=(splitM s hs).symm (y ∘ π.symm,ρ ∘ restPermM s π) := by
  funext r
  by_cases h : r ∈ Set.range s
  · obtain ⟨k,rfl⟩ := h
    have : s k=(s ∘ π) (π.symm k) := by simp
    rw [this,splitM_symm_slot,← this,splitM_symm_slot]
    rfl
  · have h' : r ∉ Set.range (s ∘ π) := fun h' => h ((mem_range_permM s π r).mp h')
    rw [splitM_symm_rest (s ∘ π) (permM_inj s hs π) y ρ ⟨r,h'⟩,splitM_symm_rest s hs _ _ ⟨r,h⟩]
    rfl

theorem readM_perm {ι : Type*} (c : Fin m → ι → J → ℝ) (K : Ten J j) (i : ι) (ρ : RestM (s ∘ π) → J) :
    readM (s ∘ π) (permM_inj s hs π) (fun k => c (π k)) K (i,ρ)=readM s hs c K (i,ρ ∘ restPermM s π) := by
  simp only [readM,splitM_perm s hs π]
  rw [← (Equiv.arrowCongr π.symm (Equiv.refl J)).sum_comp]
  refine sum_congr rfl fun y _ => ?_
  have h1 : (∏ k,c (π k) i ((Equiv.arrowCongr π.symm (Equiv.refl J)) y k))=∏ k,c k i (y k) := by
    simp only [Equiv.arrowCongr_apply,Equiv.symm_symm,Equiv.refl_apply,Function.comp_apply]
    exact Equiv.prod_comp π (fun k => c k i (y k))
  have h2 : (Equiv.arrowCongr π.symm (Equiv.refl J)) y ∘ π.symm=y := by
    funext k; simp [Equiv.arrowCongr]
  rw [h1,h2]

/-- **Relabelling the marked slots keeps the stacked squared norm.** -/
theorem readM_perm_sq {ι : Type*} [Fintype ι] (c : Fin m → ι → J → ℝ) (K : Ten J j) :
    ∑ q : ι × (RestM (s ∘ π) → J),readM (s ∘ π) (permM_inj s hs π) (fun k => c (π k)) K q^2=
      ∑ q : ι × (RestM s → J),readM s hs c K q^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [readM_perm s hs π]
  exact (Equiv.arrowCongr (restPermM s π) (Equiv.refl J)).symm.sum_comp (fun ρ => readM s hs c K (i,ρ)^2)

end relabelM

end SlabHeat3D.Tensor
