import SlabHeat3D.M4TwoOld
import SlabHeat3D.M4SymRec

/-!
# M4: a two-leg reading of a product of one-leg factors

growing.tex, proof of le:gr-coarse: each expanded term of `𝒫_j` "is a product of one-leg factors
commuting with the propagation", and "the offsets of any two-leg reading are summed at the end".
For a product `⊗_lΦ_l` of one-leg factors (`genFlow`) the factors on the two marked slots move
onto the reading columns, `c_k↦Φ_{s_k}^Tc_k`, and the factors on the unread legs, if
contractions, do not increase the reading (`readML_genFlow`).
-/

namespace SlabHeat3D.Tensor
open Function Finset FiniteMin
open scoped Matrix

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

/-- Two one-leg operators on the marked slots move onto the columns. -/
theorem readML_legOp_two' {ι : Type*} [Fintype ι] (s : Fin 2 → Fin j) (hs : Injective s) (c : Fin 2 → ι → J → ℝ)
    (F : Fin 2 → Matrix J J ℝ) (K : Ten J j) :
    readML s hs c (legOp (F 0) (s 0) (legOp (F 1) (s 1) K))=readML s hs (fun k i => (F k)ᵀ *ᵥ c k i) K := by
  refine PiLp.ext fun q => ?_
  rw [readML_apply,readML_apply,readM_legOp,readM_legOp]
  congr 1
  funext k i
  fin_cases k <;> simp [setColM]

theorem list_prod_norm_le_one' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : Type*}
    (f : α → E →L[ℝ] E) (L : List α) (hf : ∀ a ∈ L,‖f a‖ ≤ 1) : ‖(L.map f).prod‖ ≤ 1 := by
  induction L with
  | nil => simpa using ContinuousLinearMap.norm_id_le
  | cons a L ih =>
      rw [List.map_cons,List.prod_cons]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 := hf a List.mem_cons_self
      have h2 := ih fun b hb => hf b (List.mem_cons_of_mem a hb)
      nlinarith [norm_nonneg (f a),norm_nonneg (L.map f).prod]

/-- **A product of one-leg factors under a two-leg reading.** -/
theorem readML_genFlow {ι : Type*} [Fintype ι] (s : Fin 2 → Fin j) (hs : Injective s) (c : Fin 2 → ι → J → ℝ)
    (Φ : Fin j → Matrix J J ℝ) (hΦ : ∀ l,l ∉ Set.range s → ‖legOp (Φ l) l‖ ≤ 1) (d : J) (K : Ten J j) :
    ‖readML s hs c (WithLp.toLp 2 (genFlow Φ K.ofLp))‖ ≤ ‖readML s hs (fun k i => (Φ (s k))ᵀ *ᵥ c k i) K‖ := by
  set L := (List.finRange j).filter fun l => l ∉ Set.range s
  have hL : L.Nodup := (List.nodup_finRange j).filter _
  set T := (L.map fun l => legOp (Φ l) l).prod
  have hmem : ∀ l,l ∈ L ↔ l ∉ Set.range s := fun l => by simp [L]
  have n01 : s 0 ≠ s 1 := hs.ne (by decide)
  have hrange : ∀ l,l ∈ Set.range s ↔ l=s 0 ∨ l=s 1 := fun l => by
    constructor
    · rintro ⟨k,rfl⟩; fin_cases k <;> simp
    · rintro (rfl|rfl) <;> exact ⟨_,rfl⟩
  have eT : (T K).ofLp=genFlow (fun k => if k ∈ L then Φ k*1 else 1) K.ofLp := by
    have := list_genFlow Φ L hL (fun _ => 1) K
    rw [genFlow_one] at this
    exact this
  set Ψ : Fin j → Matrix J J ℝ := fun k => if k ∈ L then Φ k*1 else 1
  have hs0L : s 0 ∉ L := fun h => (hmem _).1 h ⟨0,rfl⟩
  have hs1L : s 1 ∉ L := fun h => (hmem _).1 h ⟨1,rfl⟩
  have eTK : T K=WithLp.toLp 2 (genFlow Ψ K.ofLp) := by rw [← eT]
  have h1 : legOp (Φ (s 1)) (s 1) (T K)=WithLp.toLp 2 (genFlow (update Ψ (s 1) (Φ (s 1)*Ψ (s 1))) K.ofLp) := by
    rw [eTK]
    exact congrArg (WithLp.toLp 2) (legOp_genFlow (Φ (s 1)) (s 1) Ψ K)
  have key : update (update Ψ (s 1) (Φ (s 1)*Ψ (s 1))) (s 0) (Φ (s 0)*update Ψ (s 1) (Φ (s 1)*Ψ (s 1)) (s 0))=Φ := by
    funext k
    by_cases h0 : k=s 0
    · subst h0; simp [update_of_ne n01,Ψ,hs0L]
    · by_cases h1' : k=s 1
      · subst h1'; rw [update_of_ne h0]; simp [Ψ,hs1L]
      · rw [update_of_ne h0,update_of_ne h1']
        have : k ∈ L := (hmem k).2 fun hk => by rcases (hrange k).1 hk with h|h <;> contradiction
        simp [Ψ,this]
  have eG : WithLp.toLp 2 (genFlow Φ K.ofLp)=legOp (Φ (s 0)) (s 0) (legOp (Φ (s 1)) (s 1) (T K)) := by
    rw [h1]
    have := legOp_genFlow (Φ (s 0)) (s 0) (update Ψ (s 1) (Φ (s 1)*Ψ (s 1))) K
    rw [key] at this
    rw [← this]
  rw [eG,readML_legOp_two' s hs c (fun k => Φ (s k))]
  have hT : ∀ i,(qReadM s hs d (fun k i => (Φ (s k))ᵀ *ᵥ c k i) i).comp T=
      T.comp (qReadM s hs d (fun k i => (Φ (s k))ᵀ *ᵥ c k i) i) := by
    intro i
    have : Commute (qReadM s hs d (fun k i => (Φ (s k))ᵀ *ᵥ c k i) i) T := by
      refine Commute.list_prod_right _ _ fun b hb => ?_
      obtain ⟨l,hl,rfl⟩ := List.mem_map.1 hb
      have hr : l ∉ Set.range s := (hmem l).1 hl
      refine ContinuousLinearMap.ext fun K => ?_
      exact qReadM_legOp_rest s hs d _ i (Φ l) hr K
    exact this.eq
  refine (readML_le_of_comm s hs d _ T hT K).trans ?_
  have hTn : ‖T‖ ≤ 1 := list_prod_norm_le_one' _ L fun l hl => hΦ l ((hmem l).1 hl)
  exact mul_le_of_le_one_left (norm_nonneg _) hTn

end SlabHeat3D.Tensor
