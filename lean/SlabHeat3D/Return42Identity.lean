import SlabHeat3D.Return42Rows
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "q" => fun (W : Root) (i : S) => energyTestRow W (siteTestRow i)
local notation "basis" => fun (b : J) => (Pi.single b 1 : J → ℝ)
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

theorem graph42_energy (d : S → ℂ) (t : ℝ) (v : Fin 4 → J) :
    ((graph42 d (physicalEvolution U t)).right (complexChart U⁻¹)).tensor v=
      ∑ l,∑ b,-hessian42 U d t (.inr l) b*
        attachThree (q U l) (fourthSingle (basis b)) v := by
  rw [graph42_tensor,sum_comm]
  refine sum_congr rfl fun l _ => ?_
  have e (b : J) : attachThree (q U l) (fourthSingle (basis b)) v=
      (q U l (v 0):ℂ)*q U l (v 1)*q U l (v 2)*(if v 3=b then 1 else 0) := by
    change (q U l (v 0):ℂ)*(q U l (v 1)*(q U l (v 2)*((basis b (v 3):ℂ)*1)))=_
    by_cases h : v 3=b <;> simp [Pi.single_apply,h,mul_assoc]
  simp_rw [e,←mul_assoc,mul_ite,mul_one,mul_zero]
  rw [sum_ite_eq,if_pos (Finset.mem_univ _),hessian42_entry]
  simp only [position_chart_row,position_evolution_row,position_momentum_column,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

/-- R14 (122) identifies the pure fourth part of the actual outer
force, with the Wick subtraction still taken in the Hartree law. -/
theorem graph42_test (d : S → ℂ) (t : ℝ) :
    (graph42 d (physicalEvolution U t)).test U=output42 U d t := by
  rw [diagram_inverse_chart hν he hs]
  funext x
  unfold output42 fourthInput
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,←fourth_tensor_read hν he hs,
    energyAppellTensor,graph42_energy hν he hs,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem output42_scale (d : S → ℂ) (z : ℂ) (t : ℝ) :
    output42 U (fun i => z*d i) t=z • output42 U d t := by
  funext x
  simp only [output42,fourthInput,sum_apply,Pi.smul_apply,smul_eq_mul,hessian42_entry,
    mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end
end SlabHeat3D.EulerSum
