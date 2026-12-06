import SlabHeat3D.ShortBoundary
import SlabHeat3D.ShortDuhamel
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "B" => barePeriodic ν n M
local notation "F" => forwardCost ν 1
local notation "L" => (1+1/ν^2)
def shortCovarianceCost (ν : ℝ) :=
  let a := 1+1/ν^2
  let b := forwardCost ν 1
  (a*b*(a*b*a)+a*b*(a*a))*(3*(1/ν^2)+4)

theorem short_covariance_cost_nonneg (ν : ℝ) : 0≤shortCovarianceCost ν := by
  unfold shortCovarianceCost forwardCost
  dsimp only
  positivity

private theorem assemble {a b x y r u d e : ℝ}
    (pa : 0≤a) (pb : 0≤b) (px : 0≤x) (py : 0≤y) (pr : 0≤r) (pu : 0≤u)
    (hd : d≤3*x*r+4*y) (he' : e≤3*x*r+2*y) :
    u*(a*b*(a*b*a*d))+a*b*(a*(a*e))≤
      (a*b*(a*b*a)+a*b*(a*a))*(3*r+4)*(1+u)*(x+y) := by
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)) pu)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he' pa) pa) (by positivity))) ?_
  apply sub_nonneg.mp
  ring_nf
  positivity

include hν in
theorem periodic_two_time_bound {u : ℝ} (hu : 0≤u) :
    PairBound (periodicTwoTime (n:=n) (M:=M) ν u) (L*F*L) :=
  short_cov_bound B (le_add_of_nonneg_right (by positivity)) (zero_le_one.trans (forward_cost_one oneSpring))
    (periodic_short_bounds hν) 0 (fun _ => le_rfl) hu

/-- R5 §3. Only the internal time difference is changed to the periodic
board. The denominator in hsDistance is sqrt of the number of sites. -/
theorem short_covariance_distance {u : ℝ} (hu : 0≤u) :
    hsDistance (nativeTwoTime U K⁻¹ u) (periodicTwoTime ν u)≤
      shortCovarianceCost ν*(1+u)*(ε+Real.sqrt (1/((n:ℝ)+1))) := by
  have a : 1≤L := le_add_of_nonneg_right (by positivity)
  have b : 0≤F := zero_le_one.trans (forward_cost_one oneSpring)
  have g (i : I) : 0≤friction i := by unfold friction; split_ifs <;> norm_num
  rw [native_short_cov]
  exact (short_comparison K B friction g a b (native_short_bounds hν he hs)
    (periodic_short_bounds hν) hu).trans
    (assemble (zero_le_one.trans a) b he (Real.sqrt_nonneg _) (by positivity) hu
      (short_drift_distance (n:=n) (M:=M) hν he hs) (short_chart_distance (n:=n) (M:=M) hν he hs))

end
end SlabHeat3D
