import SlabHeat3D.SpatialDistance
import SlabHeat3D.SpatialGridError
import SlabHeat3D.SpatialInputs
import SlabHeat3D.ShortContraction
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν : ℝ} (hν : 0<ν)
local notation "B" => barePeriodic ν n M
local notation "ω" => (fun k : SlabGrid n M => bareFrequency ν (gridPoint 0 k))

local notation "D₀" => complexChart (bareRoot ν n M)
local notation "F₀" => forwardCost ν 1
local notation "L₀" => (1+1/ν^2)
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

def spatialBound (ν : ℝ) :=
  let r := forwardCost ν 1
  max 1 (max ((1+1/ν^2)*r*(1+1/ν^2)+2) (max (r*(1/2)*r) ((r+2)*3*(r+2))))

def spatialCost (ν : ℝ) :=
  let G := spatialBound ν
  (96*(G^3)^3*G^2)*(2*(1+6*(forwardCost ν 1+2)*(Real.sqrt 2*2))+Real.sqrt 2*2)

def spatialRecord (D : SpatialPolynomial) (L : Mat) : Mat :=
  D.matrix*L*D.matrix

include hν in
theorem spatial_replacement {u δ : ℝ} (hu : 0≤u) (d : 0<δ) (d' : δ≤1)
    (C D : SpatialPolynomial)
    (c : ∀ x i j,‖lineSymbol ν u x i j-slabSymbol C.terms x i j‖≤δ)
    (b : ∀ x i j,‖bareSymbol ν x i j-slabSymbol D.terms x i j‖≤δ)
    (F L : Mat) (f : PairBound F (F₀*(1/2)*F₀)) (l : PairBound L 3)
    (near : hsDistance F (chartProduct (bareRoot ν n M) L)≤δ) :
    ‖signedContraction (periodicTwoTime ν u) F-signedContraction C.matrix (spatialRecord D L)‖≤
      spatialCost ν*δ := by
  have fp : 0≤F₀ := zero_le_one.trans (forward_cost_one oneSpring)
  have g : 1≤spatialBound ν := le_max_left _ _
  have a : L₀*F₀*L₀+2≤spatialBound ν := (le_max_left _ _).trans (le_max_right _ _)
  have e : F₀*(1/2)*F₀≤spatialBound ν :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have w : (F₀+2)*3*(F₀+2)≤spatialBound ν :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have cp : 0≤L₀*F₀*L₀ := by positivity
  have dx : PairBound D₀ F₀ := matrix_pair_of_action (bare_chart_action hν)
  have cx := periodic_two_time_bound (n:=n) (M:=M) hν hu
  have dc := spatial_grid_error (periodicTwoTime (n:=n) (M:=M) ν u) _
    (periodic_line_action hν u) C d.le c
  have dd := spatial_grid_error (D₀) (bareSymbol ν)
    (fun v k i => bare_chart_multiplier hν v k i) D d.le b
  have dp : 0≤F₀+2 := by positivity
  have ds := spatial_pair _ _ fp dx d' dd
  have cs := spatial_pair _ _ cp cx d' dc
  have q := matrix_pair_mul (by positivity : 0≤(F₀+2)*3) dp
    (matrix_pair_mul dp (by norm_num) ds l) ds
  have r := signed_contraction_distance g _ _ _ _
    (matrix_pair_mono cx ((le_add_of_nonneg_right (by norm_num : (0:ℝ)≤2)).trans a))
    (matrix_pair_mono f e) (matrix_pair_mono cs a) (matrix_pair_mono q w)
  have t := spatial_sandwich _ _ _ dp
    (matrix_pair_mono dx (le_add_of_nonneg_right (by norm_num))) ds l
  have z : hsDistance F (spatialRecord D L)≤δ+6*(F₀+2)*(Real.sqrt 2*(2*δ)) :=
    (hs_distance_triangle _ (chartProduct (bareRoot ν n M) L) _).trans
      (add_le_add near (t.trans (mul_le_mul_of_nonneg_left
        (spatial_distance _ _ d.le dd) (by positivity))))
  have gp := zero_le_one.trans g
  refine r.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add z (spatial_distance _ _ d.le dc)) z) (by positivity)).trans_eq ?_)
  unfold spatialCost
  dsimp only
  ring

end
end SlabHeat3D
