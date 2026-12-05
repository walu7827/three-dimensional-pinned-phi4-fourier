import SlabHeat3D.LabelSlice
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
open scoped Matrix
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Site₀" => Site n M

omit [NeZero M] in
theorem attach_perm (a : J → ℝ) (K : ComplexSlots J k) (p : Equiv.Perm (Fin k)) :
    attachLeg a (K ∘ slotPerm p)=attachLeg a K ∘ slotPerm (liftTailPerm p) := by
  funext v
  rw [←cons_tail_eta v,Function.comp_apply,lift_tail_slots]
  simp only [attachLeg,slot_head_cons,slot_tail_cons,Function.comp_apply]

omit [NeZero M] in
theorem attach_sum {Y : Type*} [Fintype Y] (a : J → ℝ) (K : Y → ComplexSlots J k) :
    attachThree a (∑ i,K i)=∑ i,attachThree a (K i) := by
  funext v
  simp only [attachThree,attachLeg,sum_apply,mul_sum]

omit [NeZero M] in
theorem attach_smul (a : J → ℝ) (K : ComplexSlots J k) (c : ℂ) :
    attachThree a (c • K)=c • attachThree a K := by
  funext v
  simp only [attachThree,attachLeg,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c]

omit [NeZero M] in
theorem attach_average (a : J → ℝ) (K : ComplexSlots J k) :
    symSlots (attachThree a (symSlots K))=symSlots (attachThree a K) := by
  conv_lhs => arg 1; arg 2; rw [symSlots]
  rw [attach_smul,attach_sum,sym_slots_smul,sym_slots_sum]
  simp only [attachThree,attach_perm,sym_slots_permute,sum_const,card_univ]
  rw [←Nat.cast_smul_eq_nsmul ℂ,smul_smul,Fintype.card_perm,Fintype.card_fin,
    Complex.ofReal_inv,Complex.ofReal_natCast,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k),one_smul]

omit [NeZero M] in
theorem marked_average (a : J → ℝ) (K : ComplexSlots J (k+1)) (i : Site₀) :
    ((k:ℂ)+1) • symSlots (attachThree a (complexMomentumSlice (symSlots K) i))=
      ∑ d,symSlots (attachThree a (labelSlice K (.inr i) d)) := by
  unfold complexMomentumSlice
  rw [←sym_slots_smul,←attach_smul,slice_average,attach_sum,sym_slots_sum]
  simp only [attach_average]

theorem raise_labelled (A : Mat) (K : ComplexSlots J (k+1)) :
    complexRaise A K= -symSlots (∑ i,∑ d,
      attachThree (energyPositionRow A i) (labelSlice K (.inr i) d)) := by
  rw [raise_average]
  simp only [rawRise,sym_slots_sum,Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_natCast,neg_smul,Finset.smul_sum,marked_average,sum_neg_distrib]

theorem raise_sym_slots (A : Mat) (K : ComplexSlots J (k+1)) :
    complexRaise A (symSlots K)=complexRaise A K := by
  rw [raise_average,raise_average,sym_slots_twice]

end
end SlabHeat3D
