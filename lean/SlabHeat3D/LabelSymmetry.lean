import SlabHeat3D.MacroDensityLimits
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open scoped Matrix
variable {X : Type*} {k : ℕ}

theorem sym_slots_sum {Y : Type*} [Fintype Y] (K : Y → ComplexSlots X k) :
    symSlots (∑ i,K i)=∑ i,symSlots (K i) := by
  funext v
  simp only [symSlots,Pi.smul_apply,smul_eq_mul,sum_apply,Function.comp_apply,←mul_sum]
  rw [sum_comm]

theorem sym_slots_smul (c : ℂ) (K : ComplexSlots X k) :
    symSlots (c • K)=c • symSlots K := by
  funext v
  simp only [symSlots,Pi.smul_apply,smul_eq_mul,sum_apply,Function.comp_apply,←mul_sum]
  exact mul_left_comm _ _ _

theorem sym_slots_permute (K : ComplexSlots X k) (p : Equiv.Perm (Fin k)) :
    symSlots (K ∘ slotPerm p)=symSlots K := by
  funext v
  simp only [symSlots,Pi.smul_apply,smul_eq_mul,sum_apply,Function.comp_apply]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight p) (fun q => K (slotPerm q v))

theorem sym_slots_fixed {K : ComplexSlots X k}
    (h : ∀ p : Equiv.Perm (Fin k),K ∘ slotPerm p=K) : symSlots K=K := by
  unfold symSlots
  simp_rw [h,sum_const,card_univ]
  rw [←Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  have e : (Fintype.card (Equiv.Perm (Fin k)):ℂ)=(k.factorial:ℂ) := by simp [Fintype.card_perm]
  rw [e,Complex.ofReal_inv,Complex.ofReal_natCast,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k),one_smul]

theorem sym_slots_twice (K : ComplexSlots X k) : symSlots (symSlots K)=symSlots K := by
  apply sym_slots_fixed
  intro p; funext v
  simp only [symSlots,Pi.smul_apply,smul_eq_mul,sum_apply,Function.comp_apply]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft p) (fun q => K (slotPerm q v))

def liftTailPerm (p : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k+1)) :=
  Equiv.Perm.decomposeFin.symm (0,p)

theorem lift_tail_slots (p : Equiv.Perm (Fin k)) (x : X) (v : Fin k → X) :
    slotPerm (liftTailPerm p) (slotCons x v)=slotCons x (slotPerm p v) := by
  funext i
  change slotCons x v (liftTailPerm p i)=_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [liftTailPerm,Equiv.Perm.decomposeFin_symm_apply_zero]
  · simp [liftTailPerm,Equiv.Perm.decomposeFin_symm_apply_succ,slotCons,slotPerm]

end
end SlabHeat3D
