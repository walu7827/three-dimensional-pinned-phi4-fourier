import SlabHeat3D.M4Slots
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# M4: readings of `m` marked slots (the two-leg reading `p_2` of le:graded / le:twoleg)

propagator.tex, le:graded: "Let `p_2(K;h)` be the largest normalized Hilbert–Schmidt norm
obtained by reading two marked legs of `K` at a common site `i` by `a_i^TS(h)^T` or
`b_i^TS(h)^T`, keeping `i` and the other legs as indices." `readM s c K (i,ρ)` reads the slots
`s k` with the columns `c k i`, stacked over `i` and the remaining labels `ρ`; `p_2` is the
case `m=2`. As for three slots (`M4Slots`): one-leg operators on a marked slot move onto its
column (`readM_legOp`), and one Bessel column family with the others bounded gives
`‖D_IK‖²≤βL^{m-1}‖K‖²` (`readM_bessel`).
-/

namespace SlabHeat3D.Tensor
open Function Finset

variable {J : Type*} [Fintype J] [DecidableEq J] {j m : ℕ}

/-- The remaining legs. -/
abbrev RestM (s : Fin m → Fin j) := {r : Fin j // r ∉ Set.range s}

/-- Labels of the marked slots and of the remaining legs. -/
noncomputable def splitM (s : Fin m → Fin j) (hs : Injective s) :
    (Fin j → J) ≃ (Fin m → J) × (RestM s → J) :=
  (Equiv.piEquivPiSubtypeProd (fun r => r ∈ Set.range s) (fun _ => J)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective s hs).symm (Equiv.refl J)) (Equiv.refl _))

variable (s : Fin m → Fin j) (hs : Injective s)

theorem splitM_symm_slot (y : Fin m → J) (ρ : RestM s → J) (k : Fin m) :
    (splitM s hs).symm (y,ρ) (s k)=y k := by
  simp only [splitM,Equiv.symm_trans_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map,
    Equiv.arrowCongr_symm,Equiv.symm_symm,Equiv.refl_symm,Equiv.piEquivPiSubtypeProd_symm_apply]
  rw [dif_pos ⟨k,rfl⟩]
  simp only [Equiv.arrowCongr_apply,Equiv.refl_apply,comp_apply]
  congr 1
  apply hs
  exact (Equiv.apply_ofInjective_symm hs ⟨s k,⟨k,rfl⟩⟩)

theorem splitM_symm_rest (y : Fin m → J) (ρ : RestM s → J) (r : RestM s) :
    (splitM s hs).symm (y,ρ) r.1=ρ r := by
  simp only [splitM,Equiv.symm_trans_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map,
    Equiv.arrowCongr_symm,Equiv.symm_symm,Equiv.refl_symm,Equiv.piEquivPiSubtypeProd_symm_apply]
  rw [dif_neg r.2]; rfl

theorem splitM_symm_update (y : Fin m → J) (ρ : RestM s → J) (k : Fin m) (x : J) :
    update ((splitM s hs).symm (y,ρ)) (s k) x=(splitM s hs).symm (update y k x,ρ) := by
  ext r
  by_cases h : r ∈ Set.range s
  · obtain ⟨k',rfl⟩ := h
    rw [splitM_symm_slot s hs]
    by_cases hk : k'=k
    · subst hk; simp
    · rw [update_of_ne (hs.ne hk),update_of_ne hk,splitM_symm_slot s hs]
  · have hr : r ≠ s k := fun e => h ⟨k,e.symm⟩
    rw [update_of_ne hr]
    exact (splitM_symm_rest s hs y ρ ⟨r,h⟩).trans (splitM_symm_rest s hs _ ρ ⟨r,h⟩).symm

theorem splitM_symm_update_rest (y : Fin m → J) (ρ : RestM s → J) (r : RestM s) (x : J) :
    update ((splitM s hs).symm (y,ρ)) r.1 x=(splitM s hs).symm (y,update ρ r x) := by
  ext r'
  by_cases h : r' ∈ Set.range s
  · obtain ⟨k',rfl⟩ := h
    have : s k' ≠ r.1 := fun e => r.2 ⟨k',e⟩
    rw [update_of_ne this,splitM_symm_slot s hs,splitM_symm_slot s hs]
  · by_cases e : r'=r.1
    · subst e
      rw [update_self,splitM_symm_rest s hs y _ r,update_self]
    · rw [update_of_ne e,splitM_symm_rest s hs y ρ ⟨r',h⟩,splitM_symm_rest s hs y _ ⟨r',h⟩,
        update_of_ne (fun q => e (congrArg Subtype.val q))]

theorem sum_splitM (f : (Fin j → J) → ℝ) :
    ∑ a,f a=∑ ρ : RestM s → J,∑ y : Fin m → J,f ((splitM s hs).symm (y,ρ)) := by
  rw [← (splitM s hs).symm.sum_comp,Fintype.sum_prod_type,sum_comm]

theorem norm_sq_splitM (K : Ten J j) :
    ‖K‖^2=∑ ρ : RestM s → J,∑ y : Fin m → J,K.ofLp ((splitM s hs).symm (y,ρ))^2 := by
  rw [EuclideanSpace.norm_sq_eq,sum_splitM s hs]
  simp [sq_abs]

/-- **The reading of `m` marked slots**, stacked over the site and the remaining legs. -/
noncomputable def readM {ι : Type*} (c : Fin m → ι → J → ℝ) (K : Ten J j) (p : ι × (RestM s → J)) : ℝ :=
  ∑ y : Fin m → J,(∏ k,c k p.1 (y k))*K.ofLp ((splitM s hs).symm (y,p.2))

/-- Columns with the `k`-th one replaced. -/
def setColM {ι : Type*} (c : Fin m → ι → J → ℝ) (k : Fin m) (d : ι → J → ℝ) : Fin m → ι → J → ℝ :=
  fun k' => if k'=k then d else c k'

/-- **A one-leg operator on a marked slot moves onto its column.** -/
theorem readM_legOp {ι : Type*} (c : Fin m → ι → J → ℝ) (M : Matrix J J ℝ) (k : Fin m) (K : Ten J j)
    (p : ι × (RestM s → J)) :
    readM s hs c (legOp M (s k) K) p=readM s hs (setColM c k fun i => M.transpose.mulVec (c k i)) K p := by
  obtain ⟨i,ρ⟩ := p
  simp only [readM,legOp_apply,splitM_symm_slot,splitM_symm_update]
  rw [sum_split k,sum_split k]
  refine sum_congr rfl fun τ _ => ?_
  have hp : ∀ (d : Fin m → ι → J → ℝ) (x : J),
      ∏ k',d k' i ((Equiv.piSplitAt k (fun _ => J)).symm (x,τ) k')=
        d k i x*∏ k' : {k' // k' ≠ k},d k'.1 i (τ k') := by
    intro d x
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ k,split_symm_apply]
    congr 1
    refine Finset.prod_congr rfl fun k' _ => ?_
    simp [Equiv.piSplitAt,k'.2]
  have hrest : ∏ k' : {k' // k' ≠ k},setColM c k (fun i => M.transpose.mulVec (c k i)) k'.1 i (τ k')=
      ∏ k' : {k' // k' ≠ k},c k'.1 i (τ k') :=
    Finset.prod_congr rfl fun k' _ => by simp [setColM,k'.2]
  simp only [hp,hrest,split_symm_apply,split_symm_update]
  simp only [setColM,if_pos rfl,if_true,↓reduceIte,Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by ring

/-- **Analysis bound**: one Bessel column family (slot `k₀`), the others of squared length
at most `L`: `‖D_IK‖²≤βL^{m-1}‖K‖²`. -/
theorem readM_bessel {ι : Type*} [Fintype ι] (c : Fin m → ι → J → ℝ) (k0 : Fin m) {β L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ v : J → ℝ,∑ i,(v ⬝ᵥ c k0 i)^2 ≤ β*(v ⬝ᵥ v))
    (hl : ∀ k,k ≠ k0 → ∀ i,c k i ⬝ᵥ c k i ≤ L) (G : Ten J j) :
    ∑ q : ι × (RestM s → J),readM s hs c G q^2 ≤ β*L^(m-1)*‖G‖^2 := by
  set Y := fun (x : J) (τ : {k // k ≠ k0} → J) => (Equiv.piSplitAt k0 (fun _ => J)).symm (x,τ)
  set g : (RestM s → J) → ({k // k ≠ k0} → J) → J → ℝ := fun ρ τ x => G.ofLp ((splitM s hs).symm (Y x τ,ρ))
  set P : ι → ({k // k ≠ k0} → J) → ℝ := fun i τ => ∏ k' : {k // k ≠ k0},c k'.1 i (τ k')
  have hY : ∀ x τ k' (h : k' ≠ k0),Y x τ k'=τ ⟨k',h⟩ := fun x τ k' h => by simp [Y,Equiv.piSplitAt,h]
  have hr : ∀ i ρ,readM s hs c G (i,ρ)=∑ τ,P i τ*(g ρ τ ⬝ᵥ c k0 i) := by
    intro i ρ
    simp only [readM]
    rw [sum_split k0]
    refine sum_congr rfl fun τ _ => ?_
    simp only [dotProduct,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ k0,split_symm_apply]
    have e : ∏ k' : {k // k ≠ k0},c k'.1 i ((Equiv.piSplitAt k0 (fun _ => J)).symm (x,τ) k'.1)=P i τ :=
      Finset.prod_congr rfl fun k' _ => by rw [show (Equiv.piSplitAt k0 (fun _ => J)).symm (x,τ)=Y x τ from rfl,hY x τ k' k'.2]
    rw [e]; simp only [g]; ring
  have hP : ∀ i,∑ τ,P i τ^2 ≤ L^(m-1) := by
    intro i
    have e : ∑ τ,P i τ^2=∏ k' : {k // k ≠ k0},∑ x,c k'.1 i x^2 := by
      rw [Fintype.prod_sum]; exact sum_congr rfl fun τ _ => by simp only [P,← Finset.prod_pow]
    rw [e]
    have hcard : Fintype.card {k : Fin m // k ≠ k0}=m-1 := by
      rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_unique]
    calc ∏ k' : {k // k ≠ k0},∑ x,c k'.1 i x^2 ≤ ∏ _k' : {k // k ≠ k0},L :=
          Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            fun k' _ => by simpa [dotProduct,sq] using hl k'.1 k'.2 i
      _ = L^(m-1) := by rw [Finset.prod_const,Finset.card_univ,hcard]
  have hpt : ∀ i ρ,readM s hs c G (i,ρ)^2 ≤ L^(m-1)*∑ τ,(g ρ τ ⬝ᵥ c k0 i)^2 := by
    intro i ρ
    rw [hr]
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_right (hP i) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [Fintype.sum_prod_type]
  calc ∑ i,∑ ρ,readM s hs c G (i,ρ)^2 ≤ ∑ i,∑ ρ,L^(m-1)*∑ τ,(g ρ τ ⬝ᵥ c k0 i)^2 :=
        sum_le_sum fun i _ => sum_le_sum fun ρ _ => hpt i ρ
    _ = L^(m-1)*∑ ρ,∑ τ,∑ i,(g ρ τ ⬝ᵥ c k0 i)^2 := by
        simp only [← mul_sum]; congr 1; rw [sum_comm]; exact sum_congr rfl fun ρ _ => sum_comm
    _ ≤ L^(m-1)*∑ ρ,∑ τ,β*(g ρ τ ⬝ᵥ g ρ τ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun ρ _ => sum_le_sum fun τ _ => hb _) (pow_nonneg hL0 _)
    _ = β*L^(m-1)*‖G‖^2 := by
        rw [norm_sq_splitM s hs]
        simp only [← mul_sum]
        have : ∀ ρ,∑ τ,g ρ τ ⬝ᵥ g ρ τ=∑ y : Fin m → J,G.ofLp ((splitM s hs).symm (y,ρ))^2 := by
          intro ρ
          rw [sum_split k0 (fun y => G.ofLp ((splitM s hs).symm (y,ρ))^2)]
          exact sum_congr rfl fun τ _ => by simp [dotProduct,g,Y,sq]
        simp only [this]; ring

theorem readM_add {ι : Type*} (c : Fin m → ι → J → ℝ) (K K' : Ten J j) (p : ι × (RestM s → J)) :
    readM s hs c (K+K') p=readM s hs c K p+readM s hs c K' p := by
  simp [readM,mul_add,sum_add_distrib]

theorem readM_smulK {ι : Type*} (c : Fin m → ι → J → ℝ) (a : ℝ) (K : Ten J j) (p : ι × (RestM s → J)) :
    readM s hs c (a • K) p=a*readM s hs c K p := by
  simp [readM,mul_sum]; exact sum_congr rfl fun _ _ => by ring

/-- The reading as a continuous linear map into the stacked space. -/
noncomputable def readML {ι : Type*} [Fintype ι] (c : Fin m → ι → J → ℝ) :
    Ten J j →L[ℝ] EuclideanSpace ℝ (ι × (RestM s → J)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun K => WithLp.toLp 2 (readM s hs c K)
      map_add' := fun K K' => by ext q; simp [readM_add]
      map_smul' := fun a K => by ext q; simp [readM_smulK] }

theorem readML_apply {ι : Type*} [Fintype ι] (c : Fin m → ι → J → ℝ) (K : Ten J j) (q : ι × (RestM s → J)) :
    readML s hs c K q=readM s hs c K q := rfl

theorem norm_readML_sq {ι : Type*} [Fintype ι] (c : Fin m → ι → J → ℝ) (K : Ten J j) :
    ‖readML s hs c K‖^2=∑ q,readM s hs c K q^2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [readML_apply,sq_abs]

/-! ### Re-embedding a reading as a tensor

`qReadM d c i K` puts the reading at site `i` back into the tensor space, with the marked slots
at the fixed label `d`. Operators on the remaining legs commute with it (`qReadM_legOp_rest`),
and `∑_i‖qReadM d c i K‖²=‖D_IK‖²` (`sum_norm_qReadM`). -/

noncomputable def qReadFun {ι : Type*} (d : J) (c : Fin m → ι → J → ℝ) (i : ι) (K : Ten J j) (a : Fin j → J) : ℝ :=
  if (splitM s hs a).1=(fun _ => d) then readM s hs c K (i,(splitM s hs a).2) else 0

noncomputable def qReadM {ι : Type*} (d : J) (c : Fin m → ι → J → ℝ) (i : ι) : Ten J j →L[ℝ] Ten J j :=
  LinearMap.toContinuousLinearMap
    { toFun := fun K => WithLp.toLp 2 (qReadFun s hs d c i K)
      map_add' := fun K K' => by
        ext a; simp only [qReadFun,PiLp.add_apply]; split_ifs <;> simp [readM_add]
      map_smul' := fun r K => by
        ext a; simp only [qReadFun,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]; split_ifs <;> simp [readM_smulK] }

theorem qReadM_apply {ι : Type*} (d : J) (c : Fin m → ι → J → ℝ) (i : ι) (K : Ten J j) (a : Fin j → J) :
    (qReadM s hs d c i K).ofLp a=qReadFun s hs d c i K a := rfl

theorem norm_qReadM_sq {ι : Type*} (d : J) (c : Fin m → ι → J → ℝ) (i : ι) (K : Ten J j) :
    ‖qReadM s hs d c i K‖^2=∑ ρ : RestM s → J,readM s hs c K (i,ρ)^2 := by
  rw [norm_sq_splitM s hs]
  refine sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_eq_single (fun _ => d)]
  · simp [qReadM_apply,qReadFun]
  · intro y _ hy
    simp [qReadM_apply,qReadFun,hy]
  · simp

theorem sum_norm_qReadM {ι : Type*} [Fintype ι] (d : J) (c : Fin m → ι → J → ℝ) (K : Ten J j) :
    ∑ i,‖qReadM s hs d c i K‖^2=‖readML s hs c K‖^2 := by
  simp only [norm_qReadM_sq,norm_readML_sq]
  rw [Fintype.sum_prod_type]

theorem splitM_update_rest (a : Fin j → J) (r : RestM s) (x : J) :
    splitM s hs (update a r.1 x)=((splitM s hs a).1,update (splitM s hs a).2 r x) := by
  have h := splitM_symm_update_rest s hs (splitM s hs a).1 (splitM s hs a).2 r x
  rw [Prod.mk.eta,Equiv.symm_apply_apply] at h
  rw [h,Equiv.apply_symm_apply]

theorem readM_legOp_rest {ι : Type*} (c : Fin m → ι → J → ℝ) (M : Matrix J J ℝ) (r : RestM s) (K : Ten J j)
    (i : ι) (ρ : RestM s → J) :
    readM s hs c (legOp M r.1 K) (i,ρ)=∑ x,M (ρ r) x*readM s hs c K (i,update ρ r x) := by
  simp only [readM,legOp_apply,splitM_symm_rest s hs _ ρ r,splitM_symm_update_rest,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

/-- **Operators on a remaining leg pass through the re-embedded reading.** -/
theorem qReadM_legOp_rest {ι : Type*} (d : J) (c : Fin m → ι → J → ℝ) (i : ι) (M : Matrix J J ℝ) {r : Fin j}
    (hr : r ∉ Set.range s) (K : Ten J j) :
    qReadM s hs d c i (legOp M r K)=legOp M r (qReadM s hs d c i K) := by
  ext a
  simp only [qReadM_apply,legOp_apply,qReadFun]
  have e : ∀ x,splitM s hs (update a r x)=((splitM s hs a).1,update (splitM s hs a).2 ⟨r,hr⟩ x) :=
    fun x => splitM_update_rest s hs a ⟨r,hr⟩ x
  simp only [e]
  have er : a r=(splitM s hs a).2 ⟨r,hr⟩ := by
    have := splitM_symm_rest s hs (splitM s hs a).1 (splitM s hs a).2 ⟨r,hr⟩
    rw [Prod.mk.eta,Equiv.symm_apply_apply] at this
    exact this.symm
  split_ifs with h
  · rw [readM_legOp_rest s hs c M ⟨r,hr⟩ K i,er]
  · simp

/-- **An operator commuting with the re-embedded readings passes through the reading with its
norm.** -/
theorem readML_le_of_comm {ι : Type*} [Fintype ι] (d : J) (c : Fin m → ι → J → ℝ) (T : Ten J j →L[ℝ] Ten J j)
    (hT : ∀ i,(qReadM s hs d c i).comp T=T.comp (qReadM s hs d c i)) (K : Ten J j) :
    ‖readML s hs c (T K)‖ ≤ ‖T‖*‖readML s hs c K‖ := by
  have h2 : ‖readML s hs c (T K)‖^2 ≤ (‖T‖*‖readML s hs c K‖)^2 := by
    rw [← sum_norm_qReadM s hs d,mul_pow,← sum_norm_qReadM s hs d,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have e : qReadM s hs d c i (T K)=T (qReadM s hs d c i K) := congrArg (fun F => F K) (hT i)
    rw [e,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg _)) two_ne_zero).1 h2

omit [Fintype J] [DecidableEq J] in
theorem comm_exp_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (Q B : V →L[ℝ] V) (h : Q.comp B=B.comp Q) (τ : ℝ) :
    Q.comp (NormedSpace.exp (τ • B))=(NormedSpace.exp (τ • B)).comp Q := by
  have hc : Commute Q (τ • B) := by
    show Q*(τ • B)=(τ • B)*Q
    rw [mul_smul_comm,smul_mul_assoc]
    exact congrArg (τ • ·) h
  exact (hc.exp_right).eq

/-- Propagation of unread legs commutes with the re-embedded reading. -/
theorem qReadM_exp_rest {ι : Type*} (d : J) (c : Fin m → ι → J → ℝ) (i : ι) (D : Matrix J J ℝ)
    (S : Finset (Fin j)) (hS : ∀ r ∈ S,r ∉ Set.range s) (τ : ℝ) :
    (qReadM s hs d c i).comp (NormedSpace.exp (τ • ∑ r ∈ S,legOp D r))=
      (NormedSpace.exp (τ • ∑ r ∈ S,legOp D r)).comp (qReadM s hs d c i) := by
  refine comm_exp_smul _ _ ?_ τ
  rw [ContinuousLinearMap.comp_finset_sum,ContinuousLinearMap.finset_sum_comp]
  refine sum_congr rfl fun r hr => ?_
  ext1 K
  exact qReadM_legOp_rest s hs d c i D (hS r hr) K

end SlabHeat3D.Tensor
