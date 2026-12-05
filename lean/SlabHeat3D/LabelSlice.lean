import SlabHeat3D.LabelSymmetry
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open scoped Matrix
variable {X : Type*} {k : ℕ}

/-- Move label d to the front. The other labels keep the order induced by the swap. -/
def labelSlice (K : ComplexSlots X (k+1)) (x : X) (d : Fin (k+1)) : ComplexSlots X k :=
  fun v => K (slotPerm (Equiv.swap 0 d) (slotCons x v))

theorem split_label_perm (x : X) (v : Fin k → X) (d : Fin (k+1)) (p : Equiv.Perm (Fin k)) :
    slotPerm (Equiv.Perm.decomposeFin.symm (d,p)).symm (slotCons x v)=
      slotPerm (Equiv.swap 0 d) (slotCons x (slotPerm p.symm v)) := by
  funext i
  let q := Equiv.Perm.decomposeFin.symm (d,p)
  obtain ⟨j,rfl⟩ := q.surjective i
  change slotCons x v (q.symm (q j))=slotCons x (slotPerm p.symm v) (Equiv.swap 0 d (q j))
  rw [q.symm_apply_apply]
  refine Fin.cases ?_ (fun r => ?_) j
  · simp [q,Equiv.Perm.decomposeFin_symm_apply_zero]
  · simp [q,Equiv.Perm.decomposeFin_symm_apply_succ,slotCons,slotPerm]

def reverseLabelPerm (m : ℕ) : Equiv.Perm (Equiv.Perm (Fin m)) :=
  ⟨fun p => p.symm,fun p => p.symm,fun _ => rfl,fun _ => rfl⟩

theorem sum_label_perm (K : ComplexSlots X (k+1)) (x : X) (v : Fin k → X) :
    (∑ q : Equiv.Perm (Fin (k+1)),K (slotPerm q (slotCons x v)))=
      ∑ d,∑ p : Equiv.Perm (Fin k),labelSlice K x d (slotPerm p v) := by
  rw [←Equiv.sum_comp (reverseLabelPerm (k+1)),←Equiv.sum_comp Equiv.Perm.decomposeFin.symm,
    Fintype.sum_prod_type]
  apply sum_congr rfl; intro d _
  rw [←Equiv.sum_comp (reverseLabelPerm k) (fun p => labelSlice K x d (slotPerm p v))]
  exact sum_congr rfl fun p _ => congrArg K (split_label_perm x v d p)

theorem slice_average (K : ComplexSlots X (k+1)) (x : X) :
    ((k:ℂ)+1) • (fun v => symSlots K (slotCons x v))=∑ d,symSlots (labelSlice K x d) := by
  funext v
  simp only [symSlots,Pi.smul_apply,smul_eq_mul,sum_apply,Function.comp_apply,
    sum_label_perm,←mul_sum,Complex.ofReal_inv,Complex.ofReal_natCast,Nat.factorial_succ]
  push_cast
  have h : (k:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

end
end SlabHeat3D
