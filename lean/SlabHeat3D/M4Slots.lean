import SlabHeat3D.M4Tensor

/-!
# M4: three marked slots of a degree-`j` tensor and the three-leg reading

growing.tex, §The three-leg weak test: "For three marked slots `I` of a
degree-`j` tensor, each read by a position or momentum column at the sites
`i,i+d_1,i+d_2` (offsets arbitrary, transversely periodic, zero outside the
slab), stack the result over `i` and the remaining legs."

`splitE s` separates the labels of the marked slots `s : Fin 3 ↪ Fin j` from
those of the remaining legs, and `read3 s c K (i,ρ)` is the reading of `K`
with the columns `c k i` on slot `s k`, stacked over the output site `i` and
the remaining labels `ρ`. `read3_legOp` moves a one-leg operator on a marked
slot onto its column (as the transpose).
-/

namespace SlabHeat3D.Tensor
open Function Finset

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

/-- The remaining legs. -/
abbrev Rest (s : Fin 3 → Fin j) := {r : Fin j // r ∉ Set.range s}

/-- Labels of the marked slots and of the remaining legs. -/
noncomputable def splitE (s : Fin 3 → Fin j) (hs : Injective s) :
    (Fin j → J) ≃ (Fin 3 → J) × (Rest s → J) :=
  (Equiv.piEquivPiSubtypeProd (fun r => r ∈ Set.range s) (fun _ => J)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective s hs).symm (Equiv.refl J)) (Equiv.refl _))

variable (s : Fin 3 → Fin j) (hs : Injective s)

theorem splitE_symm_slot (y : Fin 3 → J) (ρ : Rest s → J) (k : Fin 3) :
    (splitE s hs).symm (y,ρ) (s k)=y k := by
  simp only [splitE,Equiv.symm_trans_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map,
    Equiv.arrowCongr_symm,Equiv.symm_symm,Equiv.refl_symm,Equiv.piEquivPiSubtypeProd_symm_apply]
  rw [dif_pos ⟨k,rfl⟩]
  simp only [Equiv.arrowCongr_apply,Equiv.refl_apply,comp_apply]
  congr 1
  apply hs
  exact (Equiv.apply_ofInjective_symm hs ⟨s k,⟨k,rfl⟩⟩)

theorem splitE_symm_rest (y : Fin 3 → J) (ρ : Rest s → J) (r : Rest s) :
    (splitE s hs).symm (y,ρ) r.1=ρ r := by
  simp only [splitE,Equiv.symm_trans_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map,
    Equiv.arrowCongr_symm,Equiv.symm_symm,Equiv.refl_symm,Equiv.piEquivPiSubtypeProd_symm_apply]
  rw [dif_neg r.2]; rfl

theorem splitE_symm_update (y : Fin 3 → J) (ρ : Rest s → J) (k : Fin 3) (x : J) :
    update ((splitE s hs).symm (y,ρ)) (s k) x=(splitE s hs).symm (update y k x,ρ) := by
  ext r
  by_cases h : r ∈ Set.range s
  · obtain ⟨k',rfl⟩ := h
    rw [splitE_symm_slot s hs]
    by_cases hk : k'=k
    · subst hk; simp
    · rw [update_of_ne (hs.ne hk),update_of_ne hk,splitE_symm_slot s hs]
  · have hr : r ≠ s k := fun e => h ⟨k,e.symm⟩
    rw [update_of_ne hr]
    exact (splitE_symm_rest s hs y ρ ⟨r,h⟩).trans (splitE_symm_rest s hs _ ρ ⟨r,h⟩).symm

/-- Sums over tensor labels, with the marked slots split off. -/
theorem sum_splitE (f : (Fin j → J) → ℝ) :
    ∑ a,f a=∑ ρ : Rest s → J,∑ y : Fin 3 → J,f ((splitE s hs).symm (y,ρ)) := by
  rw [← (splitE s hs).symm.sum_comp,Fintype.sum_prod_type,sum_comm]

/-- **The three-leg reading** `D_I`, stacked over the output site and the
remaining legs. -/
noncomputable def read3 {ι : Type*} (c : Fin 3 → ι → J → ℝ) (K : Ten J j) (p : ι × (Rest s → J)) : ℝ :=
  ∑ y : Fin 3 → J,(∏ k,c k p.1 (y k))*K.ofLp ((splitE s hs).symm (y,p.2))

/-- Columns with the `k`-th one replaced. -/
def setCol {ι : Type*} (c : Fin 3 → ι → J → ℝ) (k : Fin 3) (d : ι → J → ℝ) : Fin 3 → ι → J → ℝ :=
  fun k' => if k'=k then d else c k'

/-- **A one-leg operator on a marked slot moves onto its column**:
`D_I(M_{s_k}K)=D_I'K` with the `k`-th column replaced by `Mᵀc_k`. -/
theorem read3_legOp {ι : Type*} (c : Fin 3 → ι → J → ℝ) (M : Matrix J J ℝ) (k : Fin 3) (K : Ten J j)
    (p : ι × (Rest s → J)) :
    read3 s hs c (legOp M (s k) K) p=read3 s hs (setCol c k fun i => M.transpose.mulVec (c k i)) K p := by
  obtain ⟨i,ρ⟩ := p
  simp only [read3,legOp_apply,splitE_symm_slot,splitE_symm_update]
  rw [sum_split k,sum_split k]
  refine sum_congr rfl fun τ _ => ?_
  have hp : ∀ (d : Fin 3 → ι → J → ℝ) (x : J),
      ∏ k',d k' i ((Equiv.piSplitAt k (fun _ => J)).symm (x,τ) k')=
        d k i x*∏ k' : {k' // k' ≠ k},d k'.1 i (τ k') := by
    intro d x
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ k,split_symm_apply]
    congr 1
    refine Finset.prod_congr rfl fun k' _ => ?_
    simp [Equiv.piSplitAt,k'.2]
  have hrest : ∏ k' : {k' // k' ≠ k},setCol c k (fun i => M.transpose.mulVec (c k i)) k'.1 i (τ k')=
      ∏ k' : {k' // k' ≠ k},c k'.1 i (τ k') :=
    Finset.prod_congr rfl fun k' _ => by simp [setCol,k'.2]
  simp only [hp,hrest,split_symm_apply,split_symm_update]
  simp only [setCol,if_pos rfl,if_true,↓reduceIte,Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by ring

/-- **Propagation on the three marked slots** moves onto the three columns. -/
theorem read3_three {ι : Type*} (c : Fin 3 → ι → J → ℝ) (M : Fin 3 → Matrix J J ℝ) (K : Ten J j)
    (p : ι × (Rest s → J)) :
    read3 s hs c (legOp (M 0) (s 0) (legOp (M 1) (s 1) (legOp (M 2) (s 2) K))) p=
      read3 s hs (fun k i => (M k).transpose.mulVec (c k i)) K p := by
  rw [read3_legOp,read3_legOp,read3_legOp]
  congr 1
  funext k i
  fin_cases k <;> simp [setCol]

/-- The squared norm of the stacked reading, by remaining labels. -/
theorem read3_sq {ι : Type*} [Fintype ι] (c : Fin 3 → ι → J → ℝ) (K : Ten J j) :
    ∑ p : ι × (Rest s → J),read3 s hs c K p^2=
      ∑ ρ : Rest s → J,∑ i,(∑ y : Fin 3 → J,(∏ k,c k i (y k))*K.ofLp ((splitE s hs).symm (y,ρ)))^2 := by
  rw [Fintype.sum_prod_type,sum_comm]; rfl

/-- The squared norm of a tensor, by remaining labels. -/
theorem norm_sq_splitE (K : Ten J j) :
    ‖K‖^2=∑ ρ : Rest s → J,∑ y : Fin 3 → J,K.ofLp ((splitE s hs).symm (y,ρ))^2 := by
  rw [EuclideanSpace.norm_sq_eq,sum_splitE s hs]
  simp [sq_abs]

/-! ### Operators on the remaining legs

growing.tex: `V^{(I)}=U_I^{⊗3}⊗V_{j-3}`; the factor on the unread legs passes
through the reading with its operator norm. We characterize "acting on the
remaining legs" by commuting with every one-leg operator on a marked slot. -/

/-- Scaling the columns scales the reading. -/
theorem read3_smul {ι : Type*} (c : Fin 3 → ι → J → ℝ) (lam : Fin 3 → ℝ) (K : Ten J j) (i : ι)
    (ρ : Rest s → J) :
    read3 s hs (fun k (_ : Unit) => lam k • c k i) K ((),ρ)=(∏ k,lam k)*read3 s hs c K (i,ρ) := by
  simp only [read3,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,mul_sum]
  exact sum_congr rfl fun y _ => by ring

/-- Unit columns read the entries. -/
theorem read3_unit (z : Fin 3 → J) (K : Ten J j) (ρ : Rest s → J) :
    read3 s hs (fun k (_ : Unit) => (Pi.single (z k) 1 : J → ℝ)) K ((),ρ)=K.ofLp ((splitE s hs).symm (z,ρ)) := by
  simp only [read3]
  have e : ∀ y : Fin 3 → J,(∏ k,(Pi.single (z k) 1 : J → ℝ) (y k))=if y=z then 1 else 0 := by
    intro y
    by_cases h : y=z
    · subst h; simp
    · obtain ⟨k,hk⟩ : ∃ k,y k ≠ z k := by
        by_contra hc; push_neg at hc; exact h (funext hc)
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Pi.single_apply,hk])
  simp_rw [e,ite_mul,one_mul,zero_mul]
  simp

/-- The row matrix `e_dvᵀ`. -/
def rowMat (d : J) (v : J → ℝ) : Matrix J J ℝ := Matrix.of fun x y => if x=d then v y else 0

theorem rowMat_transpose_single (d : J) (v : J → ℝ) (z : J) :
    (rowMat d v).transpose.mulVec (Pi.single z 1)=(if z=d then (1:ℝ) else 0) • v := by
  funext y
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,rowMat,Matrix.of_apply,Pi.single_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> simp

/-- The reading of the output site `i`, put back on the slots at the label `d`. -/
noncomputable def qRead {ι : Type*} (d : J) (c : Fin 3 → ι → J → ℝ) (i : ι) : Ten J j →L[ℝ] Ten J j :=
  (legOp (rowMat d (c 0 i)) (s 0)).comp ((legOp (rowMat d (c 1 i)) (s 1)).comp (legOp (rowMat d (c 2 i)) (s 2)))

theorem qRead_apply {ι : Type*} (d : J) (c : Fin 3 → ι → J → ℝ) (i : ι) (K : Ten J j) (z : Fin 3 → J)
    (ρ : Rest s → J) :
    (qRead s d c i K).ofLp ((splitE s hs).symm (z,ρ))=
      (∏ k,if z k=d then (1:ℝ) else 0)*read3 s hs c K (i,ρ) := by
  rw [← read3_unit s hs z,qRead]
  simp only [ContinuousLinearMap.comp_apply]
  rw [read3_three s hs _ (fun k => rowMat d (c k i))]
  simp only [rowMat_transpose_single]
  exact read3_smul s hs c _ K i ρ

theorem norm_qRead {ι : Type*} (d : J) (c : Fin 3 → ι → J → ℝ) (i : ι) (K : Ten J j) :
    ‖qRead s d c i K‖^2=∑ ρ : Rest s → J,read3 s hs c K (i,ρ)^2 := by
  rw [norm_sq_splitE s hs]
  refine sum_congr rfl fun ρ _ => ?_
  simp only [qRead_apply s hs,mul_pow]
  rw [← sum_mul]
  have e : ∀ z : Fin 3 → J,(∏ k,if z k=d then (1:ℝ) else 0)^2=if z=fun _ => d then 1 else 0 := by
    intro z
    by_cases h : z=fun _ => d
    · subst h; simp
    · obtain ⟨k,hk⟩ : ∃ k,z k ≠ d := by
        by_contra hc; push_neg at hc; exact h (funext hc)
      rw [if_neg h,Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])]; simp
  simp_rw [e]
  simp

/-- **Operators on the remaining legs pass through the reading**: if `T`
commutes with every one-leg operator on a marked slot, then
`‖D_ITG‖≤‖T‖‖D_IG‖`. -/
theorem read3_comm {ι : Type*} [Fintype ι] (d : J) (c : Fin 3 → ι → J → ℝ) (T : Ten J j →L[ℝ] Ten J j)
    (hT : ∀ (M : Matrix J J ℝ) (k : Fin 3),T.comp (legOp M (s k))=(legOp M (s k)).comp T) (G : Ten J j) :
    ∑ q : ι × (Rest s → J),read3 s hs c (T G) q^2 ≤ ‖T‖^2*∑ q : ι × (Rest s → J),read3 s hs c G q^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← norm_qRead s hs d c i,← norm_qRead s hs d c i]
  have hc : qRead s d c i (T G)=T (qRead s d c i G) := by
    simp only [qRead,ContinuousLinearMap.comp_apply]
    have h0 := congrArg (fun F => F (legOp (rowMat d (c 1 i)) (s 1) (legOp (rowMat d (c 2 i)) (s 2) G)))
      (hT (rowMat d (c 0 i)) 0)
    have h1 := congrArg (fun F => F (legOp (rowMat d (c 2 i)) (s 2) G)) (hT (rowMat d (c 1 i)) 1)
    have h2 := congrArg (fun F => F G) (hT (rowMat d (c 2 i)) 2)
    simp only [ContinuousLinearMap.comp_apply] at h0 h1 h2
    rw [← h2,← h1,← h0]
  rw [hc,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

/-! ### Inserted columns (the operator `E_J`)

growing.tex: "Let `E_J` insert equal-site physical columns into the slots `J`
and sum over the site." A column `v` is inserted at slot `r` of a tensor whose
slot-`r` label is the reference label `d` by the one-leg operator of
`colMat d v=ve_dᵀ`. -/

/-- The column matrix `ve_dᵀ`. -/
def colMat (d : J) (v : J → ℝ) : Matrix J J ℝ := Matrix.of fun x y => if y=d then v x else 0

theorem colMat_transpose_mulVec (d : J) (v w : J → ℝ) :
    (colMat d v).transpose.mulVec w=(v ⬝ᵥ w) • (Pi.single d 1 : J → ℝ) := by
  funext y
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,colMat,Matrix.of_apply,Pi.smul_apply,
    smul_eq_mul,Pi.single_apply]
  split_ifs <;> simp [mul_comm]

/-- **An overlapping slot**: propagating an inserted column and reading it gives
the scalar entry `v·(Fᵀc_k)` times the reading at the reference label. -/
theorem read3_overlap {ι : Type*} (c : Fin 3 → ι → J → ℝ) (F : Matrix J J ℝ) (d : J) (v : J → ℝ)
    (k : Fin 3) (G : Ten J j) (i : ι) (ρ : Rest s → J) :
    read3 s hs c (legOp F (s k) (legOp (colMat d v) (s k) G)) (i,ρ)=
      (v ⬝ᵥ F.transpose.mulVec (c k i))*read3 s hs (setCol c k fun _ => Pi.single d 1) G (i,ρ) := by
  rw [← ContinuousLinearMap.comp_apply,legOp_mul,read3_legOp,Matrix.transpose_mul]
  simp_rw [← Matrix.mulVec_mulVec,colMat_transpose_mulVec]
  simp only [read3]
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ k,Fintype.prod_eq_mul_prod_subtype_ne _ k]
  have e : ∀ (g : ι → J → ℝ) (k' : {k' // k' ≠ k}),setCol c k g k'.1=c k'.1 := fun g k' => by
    simp [setCol,k'.2]
  simp only [e]
  simp only [setCol,if_pos rfl,if_true,Pi.smul_apply,smul_eq_mul]
  ring

/-- **Operators on a remaining leg pass through `qRead`.** -/
theorem qRead_legOp_rest {ι : Type*} (d : J) (c : Fin 3 → ι → J → ℝ) (i : ι) (M : Matrix J J ℝ) {r : Fin j}
    (hr : r ∉ Set.range s) (G : Ten J j) :
    qRead s d c i (legOp M r G)=legOp M r (qRead s d c i G) := by
  have h : ∀ k,s k ≠ r := fun k e => hr ⟨k,e⟩
  have c0 := congrArg (fun T => T G) (legOp_comm (rowMat d (c 2 i)) M (h 2))
  have c1 := congrArg (fun T => T (legOp (rowMat d (c 2 i)) (s 2) G)) (legOp_comm (rowMat d (c 1 i)) M (h 1))
  have c2 := congrArg (fun T => T (legOp (rowMat d (c 1 i)) (s 1) (legOp (rowMat d (c 2 i)) (s 2) G)))
    (legOp_comm (rowMat d (c 0 i)) M (h 0))
  simp only [ContinuousLinearMap.comp_apply] at c0 c1 c2
  simp only [qRead,ContinuousLinearMap.comp_apply]
  rw [c0,c1,c2]

/-- **Analysis bound for the reading**: one Bessel column family (slot
`k₀`), the others of length at most `L`. -/
theorem read3_bessel {ι : Type*} [Fintype ι] (c : Fin 3 → ι → J → ℝ) (k0 : Fin 3) {β L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ v : J → ℝ,∑ i,(v ⬝ᵥ c k0 i)^2 ≤ β*(v ⬝ᵥ v))
    (hl : ∀ k,k ≠ k0 → ∀ i,c k i ⬝ᵥ c k i ≤ L) (G : Ten J j) :
    ∑ q : ι × (Rest s → J),read3 s hs c G q^2 ≤ β*L^2*‖G‖^2 := by
  set Y := fun (x : J) (τ : {k // k ≠ k0} → J) => (Equiv.piSplitAt k0 (fun _ => J)).symm (x,τ)
  set g : (Rest s → J) → ({k // k ≠ k0} → J) → J → ℝ := fun ρ τ x => G.ofLp ((splitE s hs).symm (Y x τ,ρ))
  set P : ι → ({k // k ≠ k0} → J) → ℝ := fun i τ => ∏ k' : {k // k ≠ k0},c k'.1 i (τ k')
  have hY : ∀ x τ k' (h : k' ≠ k0),Y x τ k'=τ ⟨k',h⟩ := fun x τ k' h => by simp [Y,Equiv.piSplitAt,h]
  have hr : ∀ i ρ,read3 s hs c G (i,ρ)=∑ τ,P i τ*(g ρ τ ⬝ᵥ c k0 i) := by
    intro i ρ
    simp only [read3]
    rw [sum_split k0]
    refine sum_congr rfl fun τ _ => ?_
    simp only [dotProduct,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ k0,split_symm_apply]
    have e : ∏ k' : {k // k ≠ k0},c k'.1 i ((Equiv.piSplitAt k0 (fun _ => J)).symm (x,τ) k'.1)=P i τ :=
      Finset.prod_congr rfl fun k' _ => by rw [show (Equiv.piSplitAt k0 (fun _ => J)).symm (x,τ)=Y x τ from rfl,hY x τ k' k'.2]
    rw [e]; simp only [g]; ring
  have hP : ∀ i,∑ τ,P i τ^2 ≤ L^2 := by
    intro i
    have e : ∑ τ,P i τ^2=∏ k' : {k // k ≠ k0},∑ x,c k'.1 i x^2 := by
      rw [Fintype.prod_sum]; exact sum_congr rfl fun τ _ => by simp only [P,← Finset.prod_pow]
    rw [e]
    have hcard : Fintype.card {k : Fin 3 // k ≠ k0}=2 := by fin_cases k0 <;> rfl
    calc ∏ k' : {k // k ≠ k0},∑ x,c k'.1 i x^2 ≤ ∏ _k' : {k // k ≠ k0},L :=
          Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            fun k' _ => by simpa [dotProduct,sq] using hl k'.1 k'.2 i
      _ = L^2 := by rw [Finset.prod_const,Finset.card_univ,hcard]
  have hpt : ∀ i ρ,read3 s hs c G (i,ρ)^2 ≤ L^2*∑ τ,(g ρ τ ⬝ᵥ c k0 i)^2 := by
    intro i ρ
    rw [hr]
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_right (hP i) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [Fintype.sum_prod_type]
  calc ∑ i,∑ ρ,read3 s hs c G (i,ρ)^2 ≤ ∑ i,∑ ρ,L^2*∑ τ,(g ρ τ ⬝ᵥ c k0 i)^2 :=
        sum_le_sum fun i _ => sum_le_sum fun ρ _ => hpt i ρ
    _ = L^2*∑ ρ,∑ τ,∑ i,(g ρ τ ⬝ᵥ c k0 i)^2 := by
        simp only [← mul_sum]; congr 1; rw [sum_comm]; exact sum_congr rfl fun ρ _ => sum_comm
    _ ≤ L^2*∑ ρ,∑ τ,β*(g ρ τ ⬝ᵥ g ρ τ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun ρ _ => sum_le_sum fun τ _ => hb _) (sq_nonneg _)
    _ = β*L^2*‖G‖^2 := by
        rw [norm_sq_splitE s hs]
        simp only [← mul_sum]
        have : ∀ ρ,∑ τ,g ρ τ ⬝ᵥ g ρ τ=∑ y : Fin 3 → J,G.ofLp ((splitE s hs).symm (y,ρ))^2 := by
          intro ρ
          rw [sum_split k0 (fun y => G.ofLp ((splitE s hs).symm (y,ρ))^2)]
          exact sum_congr rfl fun τ _ => by simp [dotProduct,g,Y,sq]
        simp only [this]; ring

/-- Synthesis from a Bessel bound: `|∑_lz_le_l|²≤β∑_lz_l²`. -/
theorem synth_dot {Λ : Type*} [Fintype Λ] (e : Λ → J → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hb : ∀ u : J → ℝ,∑ l,(u ⬝ᵥ e l)^2 ≤ β*(u ⬝ᵥ u)) (z : Λ → ℝ) :
    (∑ l,z l • e l) ⬝ᵥ (∑ l,z l • e l) ≤ β*∑ l,z l^2 := by
  set u := ∑ l,z l • e l
  have h1 : u ⬝ᵥ u=∑ l,z l*(u ⬝ᵥ e l) := by
    conv_lhs => rw [show u=∑ l,z l • e l from rfl]
    rw [dotProduct_sum]
    exact sum_congr rfl fun l _ => by rw [dotProduct_smul,smul_eq_mul]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ z fun l => u ⬝ᵥ e l
  rw [← h1] at h2
  have hu : 0 ≤ u ⬝ᵥ u := by simpa [dotProduct,sq] using Finset.sum_nonneg fun x (_ : x ∈ univ) => sq_nonneg (u x)
  have hz : 0 ≤ ∑ l,z l^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h3 : (u ⬝ᵥ u)^2 ≤ (∑ l,z l^2)*(β*(u ⬝ᵥ u)) := h2.trans (mul_le_mul_of_nonneg_left (hb u) hz)
  rcases hu.lt_or_eq with h | h
  · nlinarith
  · rw [← h]; positivity

theorem fibre_colMat (d : J) (v : J → ℝ) (r : Fin j) (K : Ten J j) (ρ : {i // i ≠ r} → J) (x : J) :
    fibre r (legOp (colMat d v) r K) ρ x=v x*fibre r K ρ d := by
  rw [fibre_legOp]
  simp [colMat]

/-- **Inserting one column** costs its length: `‖(ve_dᵀ)_rK‖²≤|v|²‖K‖²`. -/
theorem norm_insert_le (d : J) (v : J → ℝ) (r : Fin j) (K : Ten J j) :
    ‖legOp (colMat d v) r K‖^2 ≤ (v ⬝ᵥ v)*‖K‖^2 := by
  rw [norm_sq_fibre r,norm_sq_fibre r K,mul_sum]
  refine sum_le_sum fun ρ _ => ?_
  simp only [fibre_colMat,mul_pow,← sum_mul]
  calc (∑ x,v x^2)*fibre r K ρ d^2 ≤ (v ⬝ᵥ v)*fibre r K ρ d^2 := by simp [dotProduct,sq]
    _ ≤ (v ⬝ᵥ v)*∑ x,fibre r K ρ x^2 := mul_le_mul_of_nonneg_left
        (single_le_sum (f:=fun x => fibre r K ρ x^2) (fun _ _ => sq_nonneg _) (mem_univ d))
        (by simpa [dotProduct,sq] using sum_nonneg fun x (_ : x ∈ univ) => sq_nonneg (v x))

/-- **Synthesis at one slot**: inserting a Bessel family of columns at slot `r`
and summing over the site is bounded. -/
theorem synth_insert {Λ : Type*} [Fintype Λ] (d : J) (e : Λ → J → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hb : ∀ u : J → ℝ,∑ l,(u ⬝ᵥ e l)^2 ≤ β*(u ⬝ᵥ u)) (r : Fin j) (w : Λ → Ten J j) :
    ‖∑ l,legOp (colMat d (e l)) r (w l)‖^2 ≤ β*∑ l,‖w l‖^2 := by
  rw [norm_sq_fibre r]
  have hf : ∀ ρ x,fibre r (∑ l,legOp (colMat d (e l)) r (w l)) ρ x=(∑ l,fibre r (w l) ρ d • e l) x := by
    intro ρ x
    simp only [fibre,WithLp.ofLp_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine sum_congr rfl fun l _ => ?_
    have := fibre_colMat d (e l) r (w l) ρ x
    simp only [fibre] at this
    rw [this]; ring
  simp only [hf]
  calc ∑ ρ,∑ x,(∑ l,fibre r (w l) ρ d • e l) x^2
        = ∑ ρ,(∑ l,fibre r (w l) ρ d • e l) ⬝ᵥ (∑ l,fibre r (w l) ρ d • e l) := by simp [dotProduct,sq]
    _ ≤ ∑ ρ,β*∑ l,fibre r (w l) ρ d^2 := sum_le_sum fun ρ _ => synth_dot e hβ hb _
    _ = β*∑ l,∑ ρ,fibre r (w l) ρ d^2 := by rw [← mul_sum,sum_comm]
    _ ≤ β*∑ l,‖w l‖^2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_) hβ
        rw [norm_sq_fibre r]
        exact sum_le_sum fun ρ _ => single_le_sum (f:=fun x => fibre r (w l) ρ x^2) (fun _ _ => sq_nonneg _) (mem_univ d)

/-! ### Assembling `D_IU(t)^{⊗3}E_J` as `g_i=∑_lk_{il}S_l(A_iw_l)` -/

theorem read3_add {ι : Type*} (c : Fin 3 → ι → J → ℝ) (K K' : Ten J j) (p : ι × (Rest s → J)) :
    read3 s hs c (K+K') p=read3 s hs c K p+read3 s hs c K' p := by
  simp [read3,mul_add,sum_add_distrib]

theorem read3_smulK {ι : Type*} (c : Fin 3 → ι → J → ℝ) (a : ℝ) (K : Ten J j) (p : ι × (Rest s → J)) :
    read3 s hs c (a • K) p=a*read3 s hs c K p := by
  simp [read3,mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem read3_sum {ι Λ : Type*} [Fintype Λ] (c : Fin 3 → ι → J → ℝ) (K : Λ → Ten J j) (p : ι × (Rest s → J)) :
    read3 s hs c (∑ l,K l) p=∑ l,read3 s hs c (K l) p := by
  classical
  induction (univ : Finset Λ) using Finset.induction_on with
  | empty => simp [read3]
  | insert a S ha ih => rw [sum_insert ha,sum_insert ha,read3_add,ih]

/-- `qRead` is determined by the reading. -/
theorem qRead_eq_of_read3 {ι : Type*} (d : J) (c c' : Fin 3 → ι → J → ℝ) (i : ι) (K K' : Ten J j)
    (h : ∀ ρ,read3 s hs c K (i,ρ)=read3 s hs c' K' (i,ρ)) : qRead s d c i K=qRead s d c' i K' := by
  ext a
  obtain ⟨z,ρ⟩ := splitE s hs a
  have ha : a=(splitE s hs).symm ((splitE s hs) a) := ((splitE s hs).symm_apply_apply a).symm
  rw [ha]
  obtain ⟨z',ρ'⟩ := (splitE s hs) a
  rw [qRead_apply s hs,qRead_apply s hs,h]

/-- **Assembly**: if the reading of `X` at `(i,ρ)` is `∑_lk_{il}` times the
reading with columns `c'` of `S_lw_l`, and the `S_l` act on the remaining
legs, then `‖D_IX‖²=∑_i‖∑_lk_{il}S_l(A_iw_l)‖²` with `A_i` the reading
`c'` put back on the slots. -/
theorem read3_assemble {ι Λ : Type*} [Fintype ι] [Fintype Λ] (d : J) (c c' : Fin 3 → ι → J → ℝ)
    (X : Ten J j) (k : ι → Λ → ℝ) (S : Λ → Ten J j →L[ℝ] Ten J j) (w : Λ → Ten J j)
    (hS : ∀ l i K,qRead s d c' i (S l K)=S l (qRead s d c' i K))
    (h : ∀ i ρ,read3 s hs c X (i,ρ)=∑ l,k i l*read3 s hs c' (S l (w l)) (i,ρ)) :
    ∑ q : ι × (Rest s → J),read3 s hs c X q^2=∑ i,‖∑ l,k i l • S l (qRead s d c' i (w l))‖^2 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← norm_qRead s hs d c i]
  congr 2
  have e : qRead s d c i X=qRead s d c' i (∑ l,k i l • S l (w l)) := by
    refine qRead_eq_of_read3 s hs d c c' i _ _ fun ρ => ?_
    rw [h,read3_sum]
    exact sum_congr rfl fun l _ => (read3_smulK s hs _ _ _ _).symm
  rw [e,map_sum]
  exact sum_congr rfl fun l _ => by rw [map_smul,hS]

/-- Insertion at a marked slot, without propagation (`F=1`). -/
theorem read3_insert {ι : Type*} (c : Fin 3 → ι → J → ℝ) (d : J) (v : J → ℝ) (k : Fin 3) (G : Ten J j)
    (i : ι) (ρ : Rest s → J) :
    read3 s hs c (legOp (colMat d v) (s k) G) (i,ρ)=
      (v ⬝ᵥ c k i)*read3 s hs (setCol c k fun _ => Pi.single d 1) G (i,ρ) := by
  have h := read3_overlap s hs c 1 d v k G i ρ
  rw [legOp_one,ContinuousLinearMap.one_apply,Matrix.transpose_one,Matrix.one_mulVec] at h
  exact h

/-- Reading columns that do not depend on the slot replaced. -/
theorem setCol_setCol_ne {ι : Type*} (c : Fin 3 → ι → J → ℝ) {k k' : Fin 3} (h : k ≠ k') (a b : ι → J → ℝ) :
    setCol (setCol c k a) k' b k=a := by simp [setCol,h]

end SlabHeat3D.Tensor
