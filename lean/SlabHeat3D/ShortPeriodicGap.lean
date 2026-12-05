import SlabHeat3D.ShortNativeBoard
import SlabHeat3D.ChartReplacement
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
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "V" => slabVolume n M
local notation "Sq" => Matrix J J ℂ
local notation "K₀" => physicalHartree n M hν unitSpring he hs
local notation "F₀" => forwardCost ν 1

def shortPropagationBound (ν : ℝ) :=
  max ((1+1/ν)^2) ((1+1/ν^2)*forwardCost ν 1*(1+1/ν^2))

/-- Keep the input operator bound K only on the terms multiplying chart
and propagation errors. These vanish at fixed approximation order. -/
def shortPeriodicCost (ν K δ e : ℝ) :=
  let d := forwardCost ν 1
  let x := shortPropagationBound ν
  let p := x*d
  let a := d*e+x*δ
  let y := K*(d*p)
  let c := (d*p)*0+K*(p*δ+d*a)
  144*(3*p^2*p^3*y*a+3*p^3*p^2*y*a+p^3*p^3*c)

theorem short_periodic_gap {A : Sq} {K L t : ℝ} (k : 0≤K) (a : PairBound A K)
    (ht : t ∈ Icc (0:ℝ) L) :
    hsDistance (fourthOutput W A t) (periodicOutput ν A t)≤
      shortPeriodicCost ν K (hsDistance (complexChart W) (complexChart (bareRoot ν n M)))
        (shortCovarianceCost ν*(1+L)*(ε+Real.sqrt (1/((n:ℝ)+1)))) := by
  have d := zero_le_one.trans (forward_cost_one (ν:=ν) unitSpring)
  have chart : RowHSApprox V (complexChart W) (complexChart (bareRoot ν n M)) F₀
      (hsDistance (complexChart W) (complexChart (bareRoot ν n M))) :=
    ⟨d,row_frame_of_pair d (matrix_pair_of_action (hartree_chart_action hν he hs)),
      row_frame_of_pair d (matrix_pair_of_action (bare_chart_action hν)),(short_square_gap _ _).le⟩
  have prop (s : ℝ) (u : s ∈ Icc (0:ℝ) L) :
      RowHSApprox V (nativeTwoTime W K₀⁻¹ s) (periodicTwoTime ν s) (shortPropagationBound ν)
        (shortCovarianceCost ν*(1+L)*(ε+Real.sqrt (1/((n:ℝ)+1)))) := by
    have p : 0≤shortPropagationBound ν := (sq_nonneg _).trans (le_max_left _ _)
    refine ⟨p,row_frame_of_pair p (matrix_pair_mono (native_two_time_bound hν he hs u.1)
      (le_max_left _ _)),row_frame_of_pair p (matrix_pair_mono (periodic_two_time_bound hν u.1)
      (le_max_right _ _)),?_⟩
    rw [short_square_gap]
    exact (short_covariance_distance hν he hs u.1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl u.2)
        (short_covariance_cost_nonneg ν)) (by positivity))
  have b := short_row_mul (prop t ht) chart
  have z := short_row_mul (prop 0 ⟨le_rfl,ht.1.trans ht.2⟩) chart
  have y := short_row_mul (row_approx_same V k (row_frame_of_pair k a)) (short_row_mul chart b)
  rw [short_native_board hν he hs]
  exact short_output_rows (short_position_rows b) (short_position_rows z) (short_momentum_rows y)

end
end SlabHeat3D
