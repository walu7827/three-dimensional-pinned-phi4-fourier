import SlabHeat3D.EnergyPolynomialRealization
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

abbrev SlotArray (J : Type*) (d : ℕ) := (Fin d → J) → ℝ

variable {J : Type*} {d : ℕ}

def slotPerm (p : Equiv.Perm (Fin d)) : (Fin d → J) ≃ (Fin d → J) where
  toFun t := t ∘ p
  invFun t := t ∘ p.symm
  left_inv t := funext fun i => by simp
  right_inv t := funext fun i => by simp

def SlotSymmetric (a : SlotArray J d) : Prop :=
  ∀ (p : Equiv.Perm (Fin d)) t, a (slotPerm p t)=a t

def slotSym (a : SlotArray J d) (t : Fin d → J) : ℝ :=
  (∑ p : Equiv.Perm (Fin d), a (slotPerm p t))/(d.factorial:ℝ)

theorem permutation_count (d : ℕ) :
    (Fintype.card (Equiv.Perm (Fin d)):ℝ)=(d.factorial:ℝ) := by
  simp [Fintype.card_perm]

theorem slot_sym_symmetric (a : SlotArray J d) : SlotSymmetric (slotSym a) := by
  intro p t
  unfold slotSym
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft p) (fun q => a (slotPerm q t))

theorem slot_sym_fixed {a : SlotArray J d} (h : SlotSymmetric a) : slotSym a=a := by
  funext t
  unfold slotSym
  simp_rw [h _ t]
  rw [sum_const,card_univ,nsmul_eq_mul,permutation_count]
  field_simp

variable [Fintype J]

def slotPair (a b : SlotArray J d) := ∑ t, a t*b t

theorem slot_pair_sym (a : SlotArray J d) {b : SlotArray J d} (h : SlotSymmetric b) :
    slotPair (slotSym a) b=slotPair a b := by
  have e (p : Equiv.Perm (Fin d)) : (∑ t, a (slotPerm p t)*b t)=slotPair a b := by
    have u := (slotPerm (J:=J) p).sum_comp (fun t => a t*b t)
    simp only [show ∀ t, b (slotPerm p t)=b t from h p] at u
    exact u
  unfold slotPair slotSym
  simp only [div_mul_eq_mul_div,Finset.sum_mul,←Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [e]
  rw [sum_const,card_univ,nsmul_eq_mul,permutation_count]
  unfold slotPair
  field_simp

def slotSq (a : SlotArray J d) := ∑ t, (a t)^2

theorem slot_sym_contract (a : SlotArray J d) : slotSq (slotSym a)≤slotSq a := by
  have h := slot_pair_sym a (slot_sym_symmetric a)
  unfold slotPair at h
  have m := Finset.sum_nonneg (s:=univ) (fun t _ => sq_nonneg (a t-slotSym a t))
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,
    ←Finset.mul_sum] at m
  simp only [←pow_two] at h
  unfold slotSq
  linarith

def slotWeight (y : J → ℝ) (t : Fin d → J) : ℝ := ∏ i, y (t i)
def slotEval (a : SlotArray J d) (y : J → ℝ) := slotPair a (slotWeight y)

theorem slot_eval_sym (a : SlotArray J d) (y : J → ℝ) :
    slotEval (slotSym a) y=slotEval a y :=
  slot_pair_sym a (fun p t => Equiv.prod_comp p (fun i => y (t i)))


end
end SlabHeat3D
