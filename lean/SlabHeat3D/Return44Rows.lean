import SlabHeat3D.Return42Inputs
import SlabHeat3D.ExpandedBranches
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Root" => Matrix S S ℝ
local notation "Sq" => Matrix J J ℂ
local notation "Quad" => J → J → ℂ
local notation "q" => fun (W : Root) (i : S) => energyTestRow W (siteTestRow i)
local notation "basis" => fun (b : J) => (Pi.single b 1 : J → ℝ)
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U

def rowGraph44 (R : Fin 4 → S → J → ℂ) : WickDiagram n M (Fin 4) Unit Empty where
  a := Empty.elim
  d := Empty.elim
  r := fun _ => ()
  weight := fun _ _ => 1
  matrix := Empty.elim
  row := R

theorem row_graph_tensor (R : Fin 4 → S → J → ℂ) :
    (rowGraph44 R).tensor=∑ i,rowTensor (fun j => R j i) := by
  funext b
  rw [WickDiagram.tensor,←Equiv.sum_comp (Equiv.funUnique Unit S).symm]
  simp [rowGraph44,rowTensor,sum_apply]

def native44 (W : Root) (A : Quad) (t : ℝ) (j : Fin 4) (i : S) :=
  fourLabelRows W A t i j ᵥ* complexChart W

/-- In physical coordinates the first three labels are Pq E and
the last is Y E, with the Hessian taken in energy coordinates. -/
theorem native44_rows (A : Quad) (t : ℝ) (j : Fin 4) (i : S) :
    native44 U A t j i=
      (if j=3 then A (.inr i) ᵥ* complexChart U else (1 : Sq) (.inl i)) ᵥ*
        physicalEvolution U t := by
  have inv := physical_energy_root_inverse (n:=n) (M:=M) hν zero_le_one he hs
  have a : (fun b => (oneCoefficientFlow U t (energyPositionRow U⁻¹ i) b:ℂ)) ᵥ*
      complexChart U=(1 : Sq) (.inl i) ᵥ* physicalEvolution U t := by
    have e (b : J) := position_evolution_row hν he hs t i b
    simp only [return_site_row] at e
    simp_rw [←e]
    change ((physicalEvolution U t*complexChart U⁻¹)*complexChart U) (.inl i)=
      ((1 : Sq)*physicalEvolution U t) (.inl i)
    rw [Matrix.mul_assoc,short_chart_cancel _ _ inv.1,mul_one,one_mul]
  have b : flowedMomentumRow U A t i=A (.inr i) ᵥ* evolutionMatrix U t := by
    funext l
    rw [flowedMomentumRow,Matrix.vecMul,dotProduct]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  fin_cases j
  · exact a
  · exact a
  · exact a
  · change flowedMomentumRow U A t i ᵥ* complexChart U=
      (A (.inr i) ᵥ* complexChart U) ᵥ* physicalEvolution U t
    rw [b,physical_evolution_chart,Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,
      ←Matrix.mul_assoc,short_chart_cancel _ _ inv.2.1,one_mul]

def inputSlots44 (W : Root) (A : Quad) :=
  ∑ i,attachThree (energyPositionRow W⁻¹ i) (momentumRow A i)

theorem input_slots44 (A : Quad) :
    fourthInput U A= -energyAppellTensor U H (inputSlots44 U A) := by
  have e (i : S) (v : Fin 4 → J) :
      attachThree (energyPositionRow U⁻¹ i) (momentumRow A i) v=
        ∑ b,A (.inr i) b*attachThree (q U i) (fourthSingle (basis b)) v := by
    have d (b : J) : attachThree (q U i) (fourthSingle (basis b)) v=
        (q U i (v 0):ℂ)*q U i (v 1)*q U i (v 2)*(if v 3=b then 1 else 0) := by
      change (q U i (v 0):ℂ)*(q U i (v 1)*(q U i (v 2)*((basis b (v 3):ℂ)*1)))=_
      by_cases h : v 3=b <;> simp [Pi.single_apply,h,mul_assoc]
    simp_rw [d,←mul_assoc,mul_ite,mul_one,mul_zero]
    rw [sum_ite_eq,if_pos (Finset.mem_univ _),return_site_row]
    change (energyPositionRow U⁻¹ i (v 0):ℂ)*((energyPositionRow U⁻¹ i (v 1):ℂ)*((energyPositionRow U⁻¹ i (v 2):ℂ)*A (.inr i) (v 3)))=_
    ring
  funext x
  simp only [fourthInput,Pi.neg_apply,inputSlots44,sum_apply,Pi.smul_apply,smul_eq_mul,
    ←fourth_tensor_read hν he hs,energyAppellTensor,e,mul_sum,neg_mul,sum_neg_distrib]
  apply congrArg Neg.neg
  symm
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem flowed_input44 (A : Quad) {t : ℝ} (ht : 0≤t) :
    harmonicTransition U t (fourthInput U A)= -(rowGraph44 (native44 U A t)).test U := by
  have neg (f : Ph → ℂ) : harmonicTransition U t (-f)= -harmonicTransition U t f := by
    funext x
    simp only [harmonicTransition,Pi.neg_apply,integral_neg]
  rw [input_slots44 hν he hs,neg,harmonic_wick_transition hν zero_le_one he hs ht,
    inputSlots44,propagate_sum]
  simp_rw [propagate_four_rows]
  rw [←row_graph_tensor (fun j i => fourLabelRows U A t i j),diagram_chart hν he hs]
  rfl

end
end SlabHeat3D.EulerSum
