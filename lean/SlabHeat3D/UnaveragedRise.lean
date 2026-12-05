import SlabHeat3D.ShiftMarkedLegs
import SlabHeat3D.CoefficientKernel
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


/-- Attach a real row as a new first leg. -/
def attachLeg (a : J → ℝ) (K : ComplexSlots J k) (v : Fin (k+1) → J) :=
  (a (v 0):ℂ)*K (slotTail v)

def attachThree (a : J → ℝ) (K : ComplexSlots J k) :=
  attachLeg a (attachLeg a (attachLeg a K))

def complexMomentumSlice (K : ComplexSlots J (k+1)) (i : I) (t : Fin k → J) :=
  K (slotCons (.inr i) t)

/-- One labelled summand of R, before the negative multiplicity and
symmetrization. All three position rows have the momentum site's label. -/
def rawRise (A : Mat) (K : ComplexSlots J (k+1)) : ComplexSlots J (k+3) :=
  ∑ i,attachThree (energyPositionRow A i) (complexMomentumSlice K i)

theorem raw_rise_parts (A : Mat) (K : ComplexSlots J (k+1)) :
    Complex.re ∘ rawRise A K=slotInsert A (Complex.re ∘ K) ∧
    Complex.im ∘ rawRise A K=slotInsert A (Complex.im ∘ K) := by
  constructor <;> funext t <;>
    simp only [Function.comp_apply,rawRise,sum_apply,attachThree,attachLeg,complexMomentumSlice,
      Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
      slotInsert,slotCubic,mul_assoc]

theorem propagate_attach (B : Mat) (t : ℝ) (a : J → ℝ) (K : ComplexSlots J k) :
    propagateSlots B t (attachLeg a K)=attachLeg (oneCoefficientFlow B t a) (propagateSlots B t K) := by
  funext v
  obtain ⟨x,w,rfl⟩ : ∃ x w,v=slotCons x w := ⟨_,_,(cons_tail_eta v).symm⟩
  rw [propagateSlots,sum_slot_head]
  simp only [attachLeg,slot_head_cons,slot_tail_cons,tensor_entry_cons,Complex.ofReal_mul,
    ←coefficient_entry_apply B t,Complex.ofReal_sum,propagateSlots]
  rw [sum_mul]
  apply sum_congr rfl; intro y _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem propagate_three (B : Mat) (t : ℝ) (a : J → ℝ) (K : ComplexSlots J k) :
    propagateSlots B t (attachThree a K)=
      attachThree (oneCoefficientFlow B t a) (propagateSlots B t K) := by
  simp only [attachThree,propagate_attach]

theorem propagate_sum {X : Type*} [Fintype X] (B : Mat) (t : ℝ) (K : X → ComplexSlots J k) :
    propagateSlots B t (∑ i,K i)=∑ i,propagateSlots B t (K i) := by
  funext v
  simp only [propagateSlots,sum_apply,mul_sum]
  exact sum_comm

end
end SlabHeat3D
