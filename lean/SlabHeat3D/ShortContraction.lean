import SlabHeat3D.ShortComparison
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
private def commonBound (ν : ℝ) :=
  let a := 1+1/ν^2
  let b := forwardCost ν 1
  max (max 1 ((1+1/ν)^2)) (max (a*b*a) (b*(1/2)*b))

def shortContractionCost (ν : ℝ) :=
  let G := commonBound ν
  (96*(G^3)^3*G^2)*shortCovarianceCost ν

theorem short_contraction_cost_nonneg (ν : ℝ) : 0≤shortContractionCost ν := by
  have p : 1≤commonBound ν := (le_max_left _ _).trans (le_max_left _ _)
  have a := short_covariance_cost_nonneg ν
  have b := zero_le_one.trans p
  unfold shortContractionCost
  dsimp only
  positivity

theorem native_face_bound (ξ : ℝ) : PairBound (nativeFace U ξ) (F*(1/2)*F) := by
  rw [(native_face_identification hν he hs ξ).2]
  apply matrix_pair_of_action
  exact chart_product_action _ _ (zero_le_one.trans (forward_cost_one oneSpring)) (by norm_num)
    (hartree_chart_action hν he hs) (packet_action_bound (face_hessian_bound hν oneSpring he hs ξ))

/-- In (42) the phase error is handled before this replacement.
In particular the frequency is unchanged on both long legs. -/
theorem short_contraction_distance (ξ : ℝ) {u : ℝ} (hu : 0≤u) :
    ‖signedContraction (nativeTwoTime U K⁻¹ u) (nativeFace U ξ)-
      signedContraction (periodicTwoTime ν u) (nativeFace U ξ)‖≤
      shortContractionCost ν*(1+u)*(ε+Real.sqrt (1/((n:ℝ)+1))) := by
  let G := commonBound ν
  have g : 1≤G := (le_max_left _ _).trans (le_max_left _ _)
  have a : PairBound (nativeTwoTime U K⁻¹ u) G :=
    matrix_pair_mono (native_two_time_bound hν he hs hu) ((le_max_right _ _).trans (le_max_left _ _))
  have b : PairBound (periodicTwoTime (n:=n) (M:=M) ν u) G :=
    matrix_pair_mono (periodic_two_time_bound hν hu) ((le_max_left _ _).trans (le_max_right _ _))
  have c : PairBound (nativeFace U ξ) G :=
    matrix_pair_mono (native_face_bound hν he hs ξ) ((le_max_right _ _).trans (le_max_right _ _))
  have e := signed_contraction_distance g _ _ _ _ a c b c
  rw [hs_same (nativeFace U ξ),zero_add,add_zero] at e
  have p := zero_le_one.trans g
  exact e.trans ((mul_le_mul_of_nonneg_left (short_covariance_distance hν he hs hu)
    (by positivity : 0≤96*(G^3)^3*G^2)).trans_eq (by
      change _=96*(G^3)^3*G^2*shortCovarianceCost ν*(1+u)*_
      ring))

end
end SlabHeat3D
