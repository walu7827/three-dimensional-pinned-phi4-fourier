import SlabHeat3D.Return44Exchange
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

local notation "Quad" => J → J → ℂ

open Matrix

/-- In energy coordinates each labelled row evolves by the transpose
drift, including the complex Hessian row. -/
theorem labelled44_deriv (W : Root) (A : Quad) (j : Fin 4) (i : S) (a : J) (t : ℝ) :
    HasDerivAt (fun s => fourLabelRows W A s i j a)
      (∑ b,(energyDriftMatrix W b a:ℂ)*fourLabelRows W A t i j b) t := by
  by_cases h : j=3
  · subst j
    have d := HasDerivAt.fun_sum (u:=univ) (fun b _ =>
      (coefficient_entry_deriv W t a b).ofReal_comp.mul_const (A (.inr i) b))
    change HasDerivAt (fun s => flowedMomentumRow W A s i a)
      (∑ b,(energyDriftMatrix W b a:ℂ)*flowedMomentumRow W A t i b) t
    apply d.congr_deriv
    simp only [flowedMomentumRow,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  have e (s) : fourLabelRows W A s i j=fun b => (initialReading W s i b:ℂ) := by
    fin_cases j <;> first | rfl | exact (h rfl).elim
  simp_rw [e]
  have d := ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ) a).hasFDerivAt.comp_hasDerivAt
    t (one_coefficient_flow_derivative W (energyPositionRow W⁻¹ i) t)).ofReal_comp
  simpa only [Function.comp_def,ContinuousLinearMap.proj_apply,Matrix.mulVec,dotProduct,
    transpose_apply,Complex.ofReal_sum,Complex.ofReal_mul,initialReading] using d

theorem link44_deriv (A : Quad) (j : Fin 4) (i l : S) (t : ℝ) :
    HasDerivAt (fun s => rowJoin (native44 U A s j) (cov44 U) i l)
      (-returnMomentum (native44 U A t j) i l) t := by
  have sym : (complexChart U)ᵀ=complexChart U := chart_transpose
    (physical_energy_root_posDef hν zero_le_one he hs)
  have e (s) : rowJoin (native44 U A s j) (cov44 U) i l=
      ∑ a,fourLabelRows U A s i j a*(siteReadingRow U⁻¹ false l a:ℂ) := by
    change (fourLabelRows U A s i j ᵥ* complexChart U) ⬝ᵥ cov44 U l=_
    rw [←dotProduct_mulVec,←sym,Matrix.mulVec_transpose,cov44_chart hν he hs]
    rfl
  simp_rw [e]
  have d := HasDerivAt.fun_sum (u:=univ) (fun a _ =>
    (labelled44_deriv U A j i a t).mul_const (siteReadingRow U⁻¹ false l a:ℂ))
  apply d.congr_deriv
  have drift (b : J) : (∑ a,(energyDriftMatrix U b a:ℂ)*(siteReadingRow U⁻¹ false l a:ℂ))=
      -complexChart U b (.inr l) := by
    have h := congrFun (drift_position_sign hν zero_le_one he hs l) b
    rw [←sym,transpose_apply,show complexChart U (.inr l) b=complexChart U⁻¹ (.inr l) b by cases b <;> rfl]
    simpa only [Matrix.mulVec,dotProduct,Pi.neg_apply,Complex.ofReal_sum,Complex.ofReal_mul,
      Complex.ofReal_neg,complexChart,siteReadingRow,if_true] using congrArg Complex.ofReal h
  simp only [sum_mul]
  rw [sum_comm]
  rw [returnMomentum,native44,Matrix.vecMul,dotProduct,←sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [←mul_neg,←drift,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem exchange44_deriv (A : Quad) (j k : Fin 4) (i l : S) (t : ℝ) :
    HasDerivAt (fun s => rowJoin (native44 U A s j) (cov44 U) i l*
      rowJoin (native44 U A s k) (cov44 U) i l)
      (-exchange44 (native44 U A t j) (native44 U A t k) (cov44 U) i l) t := by
  apply ((link44_deriv hν he hs A j i l t).fun_mul (link44_deriv hν he hs A k i l t)).congr_deriv
  unfold exchange44
  ring

end
end SlabHeat3D.EulerSum
