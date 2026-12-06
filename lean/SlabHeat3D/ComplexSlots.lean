import SlabHeat3D.SlotContraction
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {J : Type*} [Fintype J] {d : ℕ}

abbrev ComplexSlots (J : Type*) (d : ℕ) := (Fin d → J) → ℂ

def complexSlotPower (V : ℝ) (a : ComplexSlots J d) :=
  (d.factorial:ℝ)*(∑ t, ‖a t‖^2)/V

theorem complex_slot_power_parts (V : ℝ) (a : ComplexSlots J d) :
    complexSlotPower V a=slotMetric V (Complex.re ∘ a) (Complex.re ∘ a)+
      slotMetric V (Complex.im ∘ a) (Complex.im ∘ a) := by
  have e (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,pow_two,pow_two]
  simp only [complexSlotPower,e,Finset.sum_add_distrib,slot_metric_self,slotSq,
    Function.comp_apply,mul_add,add_div]

variable {I : Type*} [Fintype I]
local notation "X" => SlabCoord I

def complexRaise (A : Matrix I I ℝ) (a : ComplexSlots X (d+1)) (t : Fin (d+3) → X) : ℂ :=
  (slotRaise A (Complex.re ∘ a) t:ℂ)+(slotRaise A (Complex.im ∘ a) t:ℂ)*Complex.I

theorem complex_raise_re (A : Matrix I I ℝ) (a : ComplexSlots X (d+1)) :
    Complex.re ∘ complexRaise A a=slotRaise A (Complex.re ∘ a) := by
  funext t
  simp [complexRaise]

theorem complex_raise_im (A : Matrix I I ℝ) (a : ComplexSlots X (d+1)) :
    Complex.im ∘ complexRaise A a=slotRaise A (Complex.im ∘ a) := by
  funext t
  simp [complexRaise]

theorem physical_complex_raise_bound {n M : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
    (a : ComplexSlots (SlabCoord (Site n M)) (d+1)) :
    let U := hartreeEnergyRoot n M hν hg he hs
    let V := slabVolume n M
    complexSlotPower V (complexRaise U⁻¹ a)≤
      (((d:ℝ)+1)^2*(d+2:ℝ)*(d+3:ℝ)/ν^6)*complexSlotPower V a := by
  intro U V
  rw [complex_slot_power_parts,complex_slot_power_parts,complex_raise_re,complex_raise_im,mul_add]
  exact add_le_add (physical_slot_factorial_bound hν hg he hs (Complex.re ∘ a))
    (physical_slot_factorial_bound hν hg he hs (Complex.im ∘ a))

end
end SlabHeat3D
