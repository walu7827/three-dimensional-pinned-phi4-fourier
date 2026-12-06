import SlabHeat3D.PairLegKernel
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {X : Type*} {d : ℕ}
local notation "J" => SlabCoord X

variable [Fintype X] [DecidableEq X]
local notation "row" => energyPositionRow

theorem pair_leg_transport {a b r s : Fin d} (ha : a≠b) (hr : r≠s) :
    ∃ p : Equiv.Perm (Fin d),p a=r ∧ p b=s := by
  let q := Equiv.swap a r
  have e : q a=r := Equiv.swap_apply_left ..
  have k : r≠q b := e ▸ q.injective.ne ha
  exact ⟨q.trans (Equiv.swap (q b) s),by
    rw [Equiv.trans_apply,e,Equiv.swap_apply_of_ne_of_ne k hr],
    by rw [Equiv.trans_apply,Equiv.swap_apply_left]⟩

def legPairing (A : Matrix X X ℝ) (a b : SlotArray J d) (r s : Fin d) :=
  ∑ t,∑ u,a t*(pairLeg A r s t u*b u)

theorem leg_pairing_perm (A : Matrix X X ℝ) {a b : SlotArray J d}
    (ha : SlotSymmetric a) (hb : SlotSymmetric b) (r s : Fin d) (p : Equiv.Perm (Fin d)) :
    legPairing A a b r s=legPairing A a b (p r) (p s) := by
  unfold legPairing
  rw [←Equiv.sum_comp (slotPerm p) (fun t => ∑ u,a t*(pairLeg A r s t u*b u))]
  apply sum_congr rfl
  intro t _
  rw [←Equiv.sum_comp (slotPerm p) (fun u => a (slotPerm p t)*(pairLeg A r s (slotPerm p t) u*b u))]
  simp_rw [ha p,hb p,pair_leg_perm]

theorem leg_pairing_sum (A : Matrix X X ℝ) {a b : SlotArray J (d+2)}
    (ha : SlotSymmetric a) (hb : SlotSymmetric b) :
    (∑ r,∑ s,legPairing A a b r s)=
      ((d:ℝ)+2)*((d:ℝ)+1)*legPairing A a b 0 (Fin.succ 0) := by
  have e (r s : Fin (d+2)) : legPairing A a b r s=
      (if r=s then 0 else legPairing A a b 0 (Fin.succ 0)) := by
    split
    · subst s
      simp [legPairing,pairLeg]
    · rename_i w
      obtain ⟨p,l,m⟩ := pair_leg_transport (a:=(0 : Fin (d+2))) (b:=Fin.succ 0) (by simp) w
      rw [←l,←m,←leg_pairing_perm A ha hb]
  have f (r : Fin (d+2)) : (∑ s,legPairing A a b r s)=
      ((d:ℝ)+1)*legPairing A a b 0 (Fin.succ 0) := by
    let c := legPairing A a b 0 (Fin.succ 0)
    have q (s : Fin (d+2)) : legPairing A a b r s=c-(if r=s then c else 0) := by
      rw [e r s]
      by_cases h : r=s <;> simp [h,c]
    rw [sum_congr rfl (fun s _ => q s),Finset.sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_eq,Finset.mem_univ,ite_true,c]
    push_cast
    ring
  simp_rw [f]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring


end
end SlabHeat3D
