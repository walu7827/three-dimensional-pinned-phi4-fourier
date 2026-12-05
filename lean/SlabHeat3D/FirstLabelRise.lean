import SlabHeat3D.AttachSymmetry
import SlabHeat3D.QuadraticTransport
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
local notation "Quad" => J → J → ℂ

theorem symmetric_half_slots {X : Type*} {H : X → X → ℂ} (h : ∀ a b,H a b=H b a) :
    symSlots (halfSlots H)=halfSlots H := by
  apply sym_slots_fixed
  intro p; funext v
  change (1/2:ℂ)*H (v (p 0)) (v (p 1))=(1/2:ℂ)*H (v 0) (v 1)
  have ne := p.injective.ne (show (0:Fin 2)≠1 by decide)
  generalize p 0=i, p 1=j at *
  fin_cases i <;> fin_cases j <;> first | contradiction | rfl | exact congrArg ((1/2:ℂ)*·) (h _ _)

def momentumRow (H : Quad) (i : Site₀) : ComplexSlots J 1 := fun v => H (.inr i) (v 0)

/-- The first derivative cancels the half in the Hessian convention. -/
theorem first_label_rise (A : Mat) {H : Quad} (h : ∀ a b,H a b=H b a) :
    complexRaise A (halfSlots H)=
      -symSlots (∑ i,attachThree (energyPositionRow A i) (momentumRow H i)) := by
  rw [raise_average,symmetric_half_slots h,rawRise]
  have e (i : Site₀) : complexMomentumSlice (halfSlots H) i=(1/2:ℂ) • momentumRow H i := rfl
  simp_rw [e,attach_smul,←Finset.smul_sum,sym_slots_smul,smul_smul]
  norm_num

theorem propagate_smul_slots (V : Mat) (t : ℝ) (K : ComplexSlots J k) (c : ℂ) :
    propagateSlots V t (c • K)=c • propagateSlots V t K := by
  funext v
  simp only [propagateSlots,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,←mul_sum]

theorem propagate_sym_slots (V : Mat) (t : ℝ) (K : ComplexSlots J k) :
    propagateSlots V t (symSlots K)=symSlots (propagateSlots V t K) := by
  simp only [symSlots,propagate_smul_slots,propagate_sum,propagate_perm]

theorem propagate_negative (V : Mat) (t : ℝ) (K : ComplexSlots J k) :
    propagateSlots V t (-K)= -propagateSlots V t K := by
  simpa using propagate_smul_slots V t K (-1)

end
end SlabHeat3D
