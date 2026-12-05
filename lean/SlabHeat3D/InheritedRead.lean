import SlabHeat3D.UnaveragedRise
import SlabHeat3D.TimedPermutations
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs


theorem timed_read_attach (B : Mat) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (a : J → ℝ) (K : ComplexSlots J k) (j : I) :
    (fun v => timedRead B h (skipMark e) c (attachLeg a K) (v,j))=
      attachLeg a (fun v => timedRead B h e c K (v,j)) := by
  funext v
  rw [←cons_tail_eta v]
  simp only [timedRead,put_skip,attachLeg,slot_head_cons,slot_tail_cons,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem timed_read_momentum (B : Mat) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (K : ComplexSlots J (k+1)) (i j : I) (v : Fin d → J) :
    timedRead B h e c (complexMomentumSlice K i) (v,j)=
      timedRead B h (skipMark e) c K (slotCons (.inr i) v,j) := by
  simp only [timedRead,complexMomentumSlice,put_skip]

/-- The two old marks survive the replacement of the first momentum
slot by three new positions. The site j of the marks stays free. -/
def inheritedTail (B : Mat) (t h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (K : ComplexSlots J (k+1)) (i j : I) :=
  propagateSlots B t (fun v => timedRead B (t+h) (skipMark e) c K (slotCons (.inr i) v,j))

theorem timed_read_sum {X : Type*} [Fintype X] (B : Mat) (h : ℝ) (e : MarkLayout k d)
    (c : Fin 2 → Bool) (K : X → ComplexSlots J k) (j : I) :
    (fun v => timedRead B h e c (∑ i,K i) (v,j))=
      ∑ i,fun v => timedRead B h e c (K i) (v,j) := by
  funext v; simp only [timedRead,sum_apply,mul_sum]
  exact sum_comm

/-- R20 (177), both marked legs old. All three new legs are
available at time t for the stationary path estimate (167). -/
theorem inherited_read_identity (B : Mat) (t h : ℝ) (e : MarkLayout k d)
    (c : Fin 2 → Bool) (K : ComplexSlots J (k+1)) (j : I) :
    (fun v => timedRead B h (skipMark (skipMark (skipMark e))) c
      (propagateSlots B t (rawRise B⁻¹ K)) (v,j))=
      ∑ i,attachThree (oneCoefficientFlow B t (energyPositionRow B⁻¹ i))
        (inheritedTail B t h e c K i j) := by
  rw [rawRise,propagate_sum,timed_read_sum]
  apply sum_congr rfl; intro i _
  rw [propagate_three]
  unfold attachThree
  rw [timed_read_attach,timed_read_attach,timed_read_attach]
  have eq : (fun v => timedRead B h e c (propagateSlots B t (complexMomentumSlice K i)) (v,j))=
      inheritedTail B t h e c K i j := by
    funext v
    rw [timed_read_propagate]
    simp only [inheritedTail,timed_read_momentum]
  rw [eq]

end
end SlabHeat3D
