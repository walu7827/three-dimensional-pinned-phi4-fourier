import SlabHeat3D.DualBalance
import SlabHeat3D.FieldCrossDecay
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ

open ProbabilityTheory
local notation "P" => LagPoint n M

def initialReading (V : VType) (s : ℝ) (i : I) :=
  oneCoefficientFlow V s (energyPositionRow V⁻¹ i)

theorem initial_port (V : VType) (s : ℝ) (i : I) :
    readPorts (initialReading V s i)=sendTrace V s i := by
  funext o
  exact (qp_dual V s i (heatSite o)).symm

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs
local notation "Λ" => lagFieldLaw (n := n) (M := M) hν hg hε hs
local notation "C₀" => hartreeProfile n M hν hg hε hs

theorem earlier_lag_balance {s t : ℝ} (h : s≤t) (i j : I) :
    lagCov U (s-t) i j=initialReading U s i ⬝ᵥ initialReading U t j+
      2*(∫ r in (0:ℝ)..s, sendTrace U (s-r) i ⬝ᵥ sendTrace U (t-r) j) := by
  let v := energyPositionRow U⁻¹ i
  let w := energyPositionRow U⁻¹ j
  let F := fun r => readPorts (oneCoefficientFlow U r v) ⬝ᵥ
    readPorts (oneCoefficientFlow U r (oneCoefficientFlow U (t-s) w))
  have k (r : ℝ) : F (s-r)=sendTrace U (s-r) i ⬝ᵥ sendTrace U (t-r) j := by
    rw [←initial_port,←initial_port]
    unfold F
    rw [←coefficient_add,show s-r+(t-s)=t-r by ring]
    rfl
  have e : (∫ r in (0:ℝ)..s, F (s-r))=∫ r in (0:ℝ)..s, F r := by
    simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left F s (a:=0) (b:=s)
  rw [lag_forward U h,dual_pair_balance hν hg hε hs _ _ s,←coefficient_add,
    show s+(t-s)=t by ring]
  simp_rw [←k,e]
  rfl

/-- The lag kernel splits exactly into equilibrium initial data and the
two physical port responses on their common time interval. -/
theorem bath_lag_balance (s t : ℝ) (i j : I) :
    lagCov U (s-t) i j=initialReading U s i ⬝ᵥ initialReading U t j+
      2*(∫ r in (0:ℝ)..min s t, sendTrace U (s-r) i ⬝ᵥ sendTrace U (t-r) j) := by
  rcases le_total s t with h|h
  · rw [min_eq_left h]
    exact earlier_lag_balance hν hg hε hs h i j
  rw [min_eq_right h,lag_swap,earlier_lag_balance hν hg hε hs h,
    dotProduct_comm (initialReading U t j)]
  simp_rw [dotProduct_comm (sendTrace U (t-_) j)]

theorem field_bath_covariance {s t : ℝ} (hs' : 0≤s) (ht : 0≤t) (i j : I) :
    IntervalIntegrable (fun r => sendTrace U (s-r) i ⬝ᵥ sendTrace U (t-r) j)
      volume 0 (min s t) ∧
    (∫ x, x (s,i)*x (t,j) ∂Λ)=initialReading U s i ⬝ᵥ initialReading U t j+
      2*(∫ r in Ioc 0 (min s t), sendTrace U (s-r) i ⬝ᵥ sendTrace U (t-r) j) := by
  have c : Continuous (fun r => sendTrace U (s-r) i ⬝ᵥ sendTrace U (t-r) j) := by
    unfold dotProduct
    apply continuous_finset_sum
    intro o _
    exact ((qp_continuous U i (heatSite o)).comp (continuous_const.sub continuous_id)).mul
      ((qp_continuous U j (heatSite o)).comp (continuous_const.sub continuous_id))
  refine ⟨c.intervalIntegrable _ _,?_⟩
  rw [(field_pair hν hg hε hs (s,i) (t,j)).2,←intervalIntegral.integral_of_le (le_min hs' ht)]
  exact bath_lag_balance hν hg hε hs s t i j


end
end SlabHeat3D
