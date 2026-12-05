import SlabHeat3D.ReturnClock
import SlabHeat3D.ReturnPosition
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
local notation "ρ" => referenceGibbs W
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "Root" => Matrix I I ℝ
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))
open ProbabilityTheory

/-- The two successive contractions in R12 §3, with the sign of each B. -/
def returnInputMatrix (U : Root) (d : I → ℂ) :=
  returnSiteMatrix U (fun i => -3*d i)

def returnRate (U : Root) (d : I → ℂ) (l : I) (t : ℝ) :=
  -3*forcePair (transportedHessian U (returnInputMatrix U d) t)
    (prow l) (energyTestRow U (siteTestRow l))

def returnDiagonal (U : Root) (d : I → ℂ) (T ξ : ℝ) (l : I) :=
  ∫ t in Ioc 0 T,portPhase ξ t*returnRate U d l t

theorem return_rate_value (U : Root) (d : I → ℂ) (l : I) (t : ℝ) :
    returnRate U d l t=
      18*∑ i,d i*(qpLeg U t i l:ℂ)*returnPosition U t i l := by
  rw [returnRate,force_pair_transport,returnInputMatrix,return_site_matrix_pair]
  simp_rw [return_kick_value,return_position_value,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem return_rate_deriv (d : I → ℂ) (l : I) (t : ℝ) :
    returnRate W d l t=
      -9*∑ i,d i*((deriv (fun s => returnPosition W s i l^2) t:ℝ):ℂ) := by
  rw [return_rate_value]
  simp_rw [return_position_sq_deriv hν he hs,mul_sum]
  exact sum_congr rfl fun i _ => by push_cast; ring

theorem return_diagonal_read (d : I → ℂ) (T ξ : ℝ) (l : I) :
    let A := returnHessian W (returnInputMatrix W d) T ξ
    (-3:ℂ)*forceDiagonal W (energyAppellTensor W ρ (halfSlots A)) l=returnDiagonal W d T ξ l := by
  intro A
  have s : ∀ a b,A a b=A b a := return_hessian_sym (return_site_sym W (fun i => -3*d i)) W T ξ
  have i (a b : J) : IntegrableOn
      (fun t => transportedHessian W (returnInputMatrix W d) t a b) (Ioc 0 T) :=
    (transport_cont _ _ _ _).integrableOn_Ioc
  rw [force_diagonal_read hν he hs s]
  unfold A returnHessian
  rw [(force_pair_integral i ξ _ _).2,returnDiagonal]
  simp_rw [returnRate,mul_left_comm (portPhase ξ _) (-3:ℂ),integral_const_mul]

theorem return_clock_projection (d : I → ℂ) (T ξ : ℝ) :
    IsHarmonicTwo W
      (returnClock W C T ξ (energyAppellTensor W ρ (halfSlots (returnInputMatrix W d))))
      (energyAppellTensor W ρ (halfSlots (returnSiteMatrix W (returnDiagonal W d T ξ)))) := by
  rw [return_clock_two hν he hs]
  have h := return_force_projection hν he hs
    (return_hessian_sym (return_site_sym W (fun i => -3*d i)) W T ξ)
  have b := funext (return_diagonal_read hν he hs d T ξ)
  dsimp only at h b
  rw [←b]
  exact h

end
end SlabHeat3D
