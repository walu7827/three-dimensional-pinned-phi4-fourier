import SlabHeat3D.ReturnParityDegree
import SlabHeat3D.ReturnReferenceSign
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "ρ" => referenceGibbs W
open Matrix

open scoped ComplexConjugate
variable {k : ℕ}

theorem return_sign_test {f g : Ph → ℂ} (a : f ∈ orthogonalTests ρ g) :
    (fun x => f (-x)) ∈ orthogonalTests ρ (fun x => g (-x)) := by
  have m := return_reference_sign (n:=n) (M:=M) p he s
  refine ⟨(m.integrable_comp a.1.aestronglyMeasurable).mpr a.1,?_⟩
  have h := integral_map m.measurable.aemeasurable (f:=fun x => conj (f x)*g x)
    (by rw [m.map_eq]; exact a.1.aestronglyMeasurable)
  rw [m.map_eq,a.2] at h
  exact h.symm

/-- The harmonic Wick representative of an even leading tensor is
even. This keeps the labelled sixth tensor unchanged when removing
the odd degrees below it. -/
theorem return_even_wick (even : (-1:ℝ)^(k+1)=1) (K : ComplexSlots J (k+1)) (x : Ph) :
    energyAppellTensor W ρ K (-x)=energyAppellTensor W ρ K x := by
  let F := energyAppellTensor W ρ K
  let V := fun y => F (-y)
  have h := harmonic_wick_grade p zero_le_one he s K
  have z (y : Ph) : energyTop W K (-y)=energyTop W K y := by
    have c : energyChart W (-y)= -energyChart W y := by
      rw [←encode_chart,←encode_chart,map_neg]
    unfold energyTop
    refine sum_congr rfl fun i _ => ?_
    rw [c,show slotWeight (-energyChart W y) i=slotWeight (energyChart W y) i by
      simp only [slotWeight,Pi.neg_apply,prod_neg,card_univ,Fintype.card_fin,even,one_mul]]
  have d : V-F ∈ phasePolys n M k := by
    have b : V-energyTop W K ∈ phasePolys n M k := by
      have e := return_sign_poly h.1
      simp only [Pi.sub_apply,z] at e
      exact e
    simpa only [sub_sub_sub_cancel_right] using (phasePolys n M k).sub_mem b h.1
  have b := return_sign_test p he s (h.2 (return_sign_poly d))
  simp only [neg_neg] at b
  have a : V-F ∈ orthogonalTests ρ (V-F) :=
    (orthogonalTests ρ (V-F)).sub_mem (return_ortho_swap b) (return_ortho_swap (h.2 d))
  exact sub_eq_zero.mp (congrFun (return_reference_zero p he s (phase_polys_continuous d) a) x)

/-- Extend the normal equations over the intervening odd degree
by global sign symmetry. -/
theorem return_even_tests (odd : (-1:ℝ)^(k+1)= -1) {f : Ph → ℂ} (hf : Function.HasTemperateGrowth f) (even : ∀ x,f (-x)=f x)
    (a : phasePolys n M k ≤ orthogonalTests ρ f) :
    phasePolys n M (k+1) ≤ orthogonalTests ρ f := by
  intro g h
  have b := a (return_even_lower odd h)
  have m := return_reference_sign (n:=n) (M:=M) p he s
  have i : Integrable (fun x => conj (g x)*f x) ρ := by
    exact fourth_complex_integrable p he s
      ((Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp (phase_polys_growth h)).mul hf)
  have t := integral_map m.measurable.aemeasurable (f:=fun x => conj (g x)*f x)
    (by rw [m.map_eq]; exact i.aestronglyMeasurable)
  have j := (m.integrable_comp i.aestronglyMeasurable).mpr i
  rw [m.map_eq] at t
  simp only [Function.comp_def,even] at t j
  refine ⟨i,?_⟩
  have e := b.2
  simp only [Pi.add_apply,map_add,add_mul] at e
  rw [integral_add i j,←t] at e
  linear_combination (norm := ring) e / 2

end
end SlabHeat3D
