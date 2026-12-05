import SlabHeat3D.ReturnSiteMatrix
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "Root" => Matrix I I ℝ
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))
open ProbabilityTheory

/-- H_il(t) of R12 §3. positionReading lists the initial site first. -/
def returnPosition (U : Root) (t : ℝ) (i l : I) := positionReading U U⁻¹ t l i

theorem return_site_row (U : Root) (i : I) :
    energyTestRow U (siteTestRow i)=energyPositionRow U⁻¹ i := by
  funext j
  rw [position_row_entries]
  cases j <;> rfl

theorem return_position_value (U : Root) (t : ℝ) (i l : I) :
    returnPosition U t i l=energyTestRow U (siteTestRow i) ⬝ᵥ
      oneStateFlow U t (energyTestRow U (siteTestRow l)) := by
  rw [returnPosition,positionReading,return_site_row,return_site_row,
    ←coefficient_state_flow_duality,dotProduct_comm]

theorem return_kick_value (U : Root) (t : ℝ) (i l : I) :
    qpLeg U t i l=energyTestRow U (siteTestRow i) ⬝ᵥ oneStateFlow U t (prow l) := by
  rw [return_site_row,←coefficient_state_flow_duality,dotProduct_single,mul_one,qp_dual]

theorem return_position_deriv (t : ℝ) (i l : I) :
    HasDerivAt (fun s => returnPosition W s i l) (-qpLeg W t i l) t := by
  simp_rw [return_position_value,return_kick_value]
  have h (a : J) := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ) a).hasFDerivAt.comp_hasDerivAt
    t (force_position_flow hν he hs l t)
  simpa only [dotProduct,Function.comp_def,ContinuousLinearMap.proj_apply,Pi.neg_apply,
    mul_neg,sum_neg_distrib] using
    HasDerivAt.fun_sum (u:=univ) (fun a _ => (h a).const_mul (qrow i a))

theorem return_position_sq_deriv (t : ℝ) (i l : I) :
    deriv (fun s => returnPosition W s i l^2) t=
      -2*qpLeg W t i l*returnPosition W t i l := by
  refine ((return_position_deriv hν he hs t i l).pow 2).deriv.trans ?_
  norm_num
  ring

theorem return_column_mass {t : ℝ} (ht : 0≤t) (l : I) :
    legMass (fun i => returnPosition W t i l)≤(1/ν^2)^2 ∧
    legMass (fun i => qpLeg W t i l)≤1/ν^2 := by
  refine ⟨(physical_position_row_column hν unitSpring he hs ht l).1,?_⟩
  have b : legMass (prow l)=1 := by simp [legMass,Pi.single_apply,ite_pow]
  have a := physical_propagated_position_analysis hν unitSpring he hs (prow l) ht
  rw [b,mul_one] at a
  simpa only [qp_dual,single_dotProduct,one_mul] using a

end
end SlabHeat3D
