import SlabHeat3D.M4TwoProp
import SlabHeat3D.M4RiseSplit

/-!
# M4: le:twoleg, both marked legs old: the reading passes to the previous level

propagator.tex, proof of le:twoleg: "If both marked legs are old, read them from `T_i` at a
common site after the additional time `t+h`, treating that site as a free label. These readings
do not involve the leg chosen for the next rise, so they can be done on `Y_{l-1}` before taking
the column `b_i` ... The unread old legs then act by `S(t)^T`, which is bounded."

* `qReadM_insJ_dis`: a reading at slots disjoint from the insertion passes through it;
* `readML_exp_out`: the propagation of the remaining legs moves onto the columns of the two
  marked legs, `e^{tC}c`, the unread legs act by a contraction;
* `qReadM_riseTen`, `riseTen_read_sq`: reading two old slots of `riseTen a σ` is reading `a` at
  the corresponding slots, which avoid the rise leg, and
  `∑_l‖D_s riseTen a σ l‖²≤‖D_{s'}a‖²`;
* `old_slot`: a slot that is not new is old.
-/

namespace SlabHeat3D.Tensor
open Function Finset FiniteMin
open scoped Matrix

variable {J : Type*} [Fintype J] [DecidableEq J] {j m : ℕ}

theorem splitM_fst (s : Fin m → Fin j) (hs : Injective s) (a : Fin j → J) (k : Fin m) :
    (splitM s hs a).1 k=a (s k) := by
  have h := splitM_symm_slot s hs (splitM s hs a).1 (splitM s hs a).2 k
  rw [Prod.mk.eta,Equiv.symm_apply_apply] at h
  exact h.symm

theorem splitM_snd (s : Fin m → Fin j) (hs : Injective s) (a : Fin j → J) (r : RestM s) :
    (splitM s hs a).2 r=a r.1 := by
  have h := splitM_symm_rest s hs (splitM s hs a).1 (splitM s hs a).2 r
  rw [Prod.mk.eta,Equiv.symm_apply_apply] at h
  exact h.symm

/-- **A reading at slots disjoint from an insertion passes through it.** -/
theorem qReadM_insJ_dis {Λ ι : Type*} [Fintype Λ] (s : Fin m → Fin j) (hs : Injective s) (sJ : Fin 3 → Fin j)
    (hdis : ∀ k,sJ k ∉ Set.range s) (d dd : J) (c : Fin m → ι → J → ℝ) (i : ι) (e : Fin 3 → Λ → J → ℝ)
    (z : Λ → Ten J j) :
    qReadM s hs d c i (insJ sJ dd e z)=insJ sJ dd e (fun l => qReadM s hs d c i (z l)) := by
  simp only [insJ,map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [qReadM_legOp_rest s hs d c i _ (hdis _),qReadM_legOp_rest s hs d c i _ (hdis _),
    qReadM_legOp_rest s hs d c i _ (hdis _)]

/-- The same one-leg operator on both marked slots moves onto both columns. -/
theorem readML_legOp_two {ι : Type*} [Fintype ι] (s : Fin 2 → Fin j) (hs : Injective s) (c : Fin 2 → ι → J → ℝ)
    (F : Matrix J J ℝ) (K : Ten J j) :
    readML s hs c (legOp F (s 0) (legOp F (s 1) K))=readML s hs (fun k i => Fᵀ *ᵥ c k i) K := by
  refine PiLp.ext fun q => ?_
  rw [readML_apply,readML_apply,readM_legOp,readM_legOp]
  congr 1
  funext k i
  fin_cases k <;> simp [setColM]

theorem exp_legs_erase (A : Matrix J J ℝ) (S : Finset (Fin j)) {a : Fin j} (ha : a ∈ S) (τ : ℝ) :
    NormedSpace.exp (τ • ∑ r ∈ S,legOp A r)=
      (legOp (flowMat A τ) a).comp (NormedSpace.exp (τ • ∑ r ∈ S.erase a,legOp A r)) := by
  let +nondep : NormedAlgebra ℚ (Ten J j →L[ℝ] Ten J j) := .restrictScalars ℚ ℝ _
  have hc0 : Commute (legOp A a) (∑ r ∈ S.erase a,legOp A r) := by
    refine Commute.sum_right _ _ _ fun r hr => ?_
    have : a ≠ r := (Finset.ne_of_mem_erase hr).symm
    exact legOp_comm A A this
  have hc : Commute (τ • legOp A a) (τ • ∑ r ∈ S.erase a,legOp A r) := comm_smul_smul hc0 τ τ
  rw [← Finset.add_sum_erase S (fun r => legOp A r) ha,smul_add,NormedSpace.exp_add_of_commute hc,exp_legOp]
  rfl

/-- **The propagation of the remaining legs**: on the two marked slots it moves onto the
columns, on the unread legs it is a contraction. -/
theorem readML_exp_out {ι : Type*} [Fintype ι] (s : Fin 2 → Fin j) (hs : Injective s) (c : Fin 2 → ι → J → ℝ)
    (A : Matrix J J ℝ) (S : Finset (Fin j)) (h0 : s 0 ∈ S) (h1 : s 1 ∈ S) (τ : ℝ) (d : J)
    (hexp : ‖NormedSpace.exp (τ • ∑ r ∈ (S.erase (s 0)).erase (s 1),legOp A r)‖ ≤ 1) (K : Ten J j) :
    ‖readML s hs c (NormedSpace.exp (τ • ∑ r ∈ S,legOp A r) K)‖ ≤ ‖readML s hs (fun k i => (flowMat A τ)ᵀ *ᵥ c k i) K‖ := by
  have n01 : s 1 ≠ s 0 := hs.ne (by decide)
  rw [exp_legs_erase A S h0,exp_legs_erase A _ (Finset.mem_erase.2 ⟨n01,h1⟩)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [readML_legOp_two]
  set R := (S.erase (s 0)).erase (s 1)
  have hR : ∀ r ∈ R,r ∉ Set.range s := by
    rintro r hr ⟨k,rfl⟩
    fin_cases k
    · exact (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1 rfl
    · exact (Finset.mem_erase.1 hr).1 rfl
  refine (readML_le_of_comm s hs d _ _ (fun i => qReadM_exp_rest s hs d _ i A R hR τ) K).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) hexp

end SlabHeat3D.Tensor

namespace SlabHeat3D
open Function Finset Tensor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
local notation "J" => SlabCoord I

theorem riseRest_inj (σ : Equiv.Perm (Fin (d+3))) : Injective (riseRest σ) := by
  intro m m' e
  have := σ.injective e
  simp only [Fin.mk.injEq] at this
  exact Fin.ext (by omega)

/-- **A slot that is not new is old.** -/
theorem old_slot (σ : Equiv.Perm (Fin (d+3))) {r : Fin (d+3)} (hr : r ∉ Set.range (riseSlots σ)) :
    ∃ m,riseRest σ m=r := by
  set q := σ.symm r
  have hq : 3 ≤ q.val := by
    by_contra h
    push_neg at h
    exact hr ⟨⟨q.val,h⟩,by simp [riseSlots,q]⟩
  refine ⟨⟨q.val-3,by omega⟩,?_⟩
  have : (⟨q.val-3+3,by omega⟩ : Fin (d+3))=q := Fin.ext (by simp; omega)
  simp only [riseRest,this,q,Equiv.apply_symm_apply]

variable (σ : Equiv.Perm (Fin (d+3))) (s2' : Fin 2 → Fin d) (hs2' : Injective s2')

/-- The two old slots of the risen tensor. -/
def oldSlots : Fin 2 → Fin (d+3) := fun k => riseRest σ (s2' k)

/-- The same slots in the previous tensor, after its rise leg. -/
def prevSlots : Fin 2 → Fin (d+1) := fun k => (s2' k).succ

include hs2' in
theorem oldSlots_inj : Injective (oldSlots σ s2') := (riseRest_inj σ).comp hs2'

include hs2' in
theorem prevSlots_inj : Injective (prevSlots s2') := (Fin.succ_injective _).comp hs2'

/-- **Reading two old slots of `riseTen a σ` is reading `a` at the same slots.** -/
theorem qReadM_riseTen {ι : Type*} (a : SlotArray J (d+1)) (dd d0 : J) (c : Fin 2 → ι → J → ℝ) (i : ι) (l : I) :
    qReadM (oldSlots σ s2') (oldSlots_inj σ s2' hs2') d0 c i (riseTen a σ dd l)=
      riseTen (qReadM (prevSlots s2') (prevSlots_inj s2' hs2') d0 c i (WithLp.toLp 2 a)).ofLp σ dd l := by
  refine PiLp.ext fun t => ?_
  set v : Fin (d+1) → J := slotCons (.inr l) (fun m => t (riseRest σ m))
  have hfst : (splitM (prevSlots s2') (prevSlots_inj s2' hs2') v).1=(splitM (oldSlots σ s2') (oldSlots_inj σ s2' hs2') t).1 := by
    funext k; rw [splitM_fst,splitM_fst]; rfl
  have hslot : ∀ y k,(splitM (oldSlots σ s2') (oldSlots_inj σ s2' hs2')).symm (y,(splitM (oldSlots σ s2') (oldSlots_inj σ s2' hs2') t).2) (riseSlots σ k)=t (riseSlots σ k) := by
    intro y k
    have hr : riseSlots σ k ∉ Set.range (oldSlots σ s2') := by rintro ⟨k',e⟩; exact rest_ne_slots σ (s2' k') k e
    rw [splitM_symm_rest (oldSlots σ s2') (oldSlots_inj σ s2' hs2') y _ ⟨_,hr⟩,splitM_snd]
  have hv : ∀ y,slotCons (.inr l) (fun m => (splitM (oldSlots σ s2') (oldSlots_inj σ s2' hs2')).symm (y,(splitM (oldSlots σ s2') (oldSlots_inj σ s2' hs2') t).2) (riseRest σ m))=
      (splitM (prevSlots s2') (prevSlots_inj s2' hs2')).symm (y,(splitM (prevSlots s2') (prevSlots_inj s2' hs2') v).2) := by
    intro y
    funext x
    refine Fin.cases ?_ (fun m => ?_) x
    · have h0 : (0 : Fin (d+1)) ∉ Set.range (prevSlots s2') := by rintro ⟨k,e⟩; exact Fin.succ_ne_zero _ e
      rw [splitM_symm_rest (prevSlots s2') (prevSlots_inj s2' hs2') y _ ⟨0,h0⟩,splitM_snd]; rfl
    · by_cases hm : m ∈ Set.range s2'
      · obtain ⟨k,rfl⟩ := hm
        have e1 : riseRest σ (s2' k)=(oldSlots σ s2') k := rfl
        have e2 : (s2' k).succ=(prevSlots s2') k := rfl
        simp only [slotCons,Fin.cons_succ]
        rw [e1,e2,splitM_symm_slot,splitM_symm_slot]
      · have h1 : riseRest σ m ∉ Set.range (oldSlots σ s2') := by rintro ⟨k,e⟩; exact hm ⟨k,riseRest_inj σ e⟩
        have h2 : m.succ ∉ Set.range (prevSlots s2') := by rintro ⟨k,e⟩; exact hm ⟨k,Fin.succ_injective _ e⟩
        simp only [slotCons,Fin.cons_succ]
        rw [splitM_symm_rest (oldSlots σ s2') (oldSlots_inj σ s2' hs2') y _ ⟨_,h1⟩,splitM_symm_rest (prevSlots s2') (prevSlots_inj s2' hs2') y _ ⟨_,h2⟩,splitM_snd,splitM_snd]
        rfl
  simp only [qReadM_apply,qReadFun,riseTen,WithLp.ofLp_toLp,readM,hfst,hslot,hv]
  by_cases h3 : ∀ k : Fin 3,t (riseSlots σ k)=dd
  · simp only [if_pos h3]
    simp only [show (slotCons (Sum.inr l) fun m => t (riseRest σ m))=v from rfl,hfst]
  · simp only [if_neg h3,mul_zero,sum_const_zero,ite_self]

/-- **`∑_l‖D_s riseTen a σ l‖²≤‖D_{s'}a‖²`** for two old slots. -/
theorem riseTen_read_sq {ι : Type*} [Fintype ι] (a : SlotArray J (d+1)) (dd : J) (c : Fin 2 → ι → J → ℝ) :
    ∑ l,‖readML (oldSlots σ s2') (oldSlots_inj σ s2' hs2') c (riseTen a σ dd l)‖^2 ≤
      ‖readML (prevSlots s2') (prevSlots_inj s2' hs2') c (WithLp.toLp 2 a)‖^2 := by
  rw [← sum_norm_qReadM _ _ dd]
  simp_rw [← sum_norm_qReadM _ _ dd,qReadM_riseTen σ s2' hs2']
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  have := riseTen_norm (qReadM (prevSlots s2') (prevSlots_inj s2' hs2') dd c i (WithLp.toLp 2 a)).ofLp σ dd
  simpa using this

/-- `riseTen` as a continuous linear map of the input. -/
def riseTenL (σ : Equiv.Perm (Fin (d+3))) (dd : J) (l : I) : Ten J (d+1) →L[ℝ] Ten J (d+3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => riseTen a.ofLp σ dd l
      map_add' := fun a b => by
        refine PiLp.ext fun t => ?_
        simp only [riseTen,WithLp.ofLp_add,PiLp.add_apply,Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun r a => by
        refine PiLp.ext fun t => ?_
        simp only [riseTen,WithLp.ofLp_smul,PiLp.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
        split_ifs <;> simp }

theorem riseTenL_apply (σ : Equiv.Perm (Fin (d+3))) (dd : J) (l : I) (a : Ten J (d+1)) :
    riseTenL σ dd l a=riseTen a.ofLp σ dd l := rfl

end

end SlabHeat3D
