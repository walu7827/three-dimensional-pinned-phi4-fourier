import SlabHeat3D.ReturnProducts
import SlabHeat3D.ReturnPhysicalFrame
import SlabHeat3D.NewLegCovariance
import SlabHeat3D.SlabPositionDecay
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix Interval
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Quad" => J → J → ℂ
local notation "Root" => Matrix I I ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs

theorem return_momentum_columns {P : I → J → ℂ} {K : ℝ} (k : 0≤K) (p : ReturnFrame P K) :
    ReturnFrame (returnMomentum P) K := by
  have a := return_frame_join k zero_le_one p (return_momentum_frame (n:=n) (M:=M))
  simpa [Pi.single_apply,mul_ite,returnMomentum] using a

theorem return_link_covariance (U : Root) (t : ℝ) (i l : I) :
    returnLink (fun i j => (oneCoefficientFlow U t (energyTestRow U (siteTestRow i)) j:ℂ))
      (fun l j => (energyTestRow U (siteTestRow l) j:ℂ)) i l =
      (newLegEntry U t false i l:ℂ) := by
  rw [new_leg_position,←returnPosition,return_position_value,←coefficient_state_flow_duality]
  simp only [returnLink,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul]

def returnMatrixCost (ν K D : ℝ) := 144*K*(1/ν)^4*newLegCost ν 1 D

theorem return_matrix_cost_nonneg {K D : ℝ} (k : 0≤K) (d : 0<D) :
    0≤returnMatrixCost ν K D := by
  have v := new_leg_cost_pos (ν:=ν) unitSpring d
  unfold returnMatrixCost
  positivity

/-- R12 §3 and the first bullet of R13 (115). No site or frequency
factor is charged when reattaching the free rows. -/
theorem return_matrix_decay {A : Quad} {K D t : ℝ} (k : 0≤K) (a : PairBound A K)
    (ht : 0≤t) (d : 0<D)
    (decay : ∀ s ∈ Icc (0:ℝ) t,positionMaximum W W⁻¹ s≤D*(1+s)^(-((7:ℝ)/6))) :
    PairBound (fourthOutput W A t) (returnMatrixCost ν K D*markDecay t) := by
  have p := return_propagated_frame hν he hs ht (n:=n) (M:=M)
  have r := return_position_frame hν he hs (n:=n) (M:=M)
  have y := return_flowed_frame hν he hs k a ht
  have l : 0≤1/ν := by positivity
  have b := mul_nonneg (new_leg_cost_pos (ν:=ν) unitSpring d).le (mark_decay_pos ht).le
  rw [return_products_eq,returnMatrixCost,mul_assoc _ (newLegCost ν 1 D)]
  apply return_products_bound b l k p r y (return_momentum_columns l p) (return_momentum_columns k y)
  intro i j
  rw [return_link_covariance,Complex.norm_real,Real.norm_eq_abs]
  exact new_leg_entry_bound hν unitSpring he hs ht d.le decay false i j

end
end SlabHeat3D
