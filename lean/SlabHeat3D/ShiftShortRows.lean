import SlabHeat3D.ShortPeriodicRead
import SlabHeat3D.SpatialDistance
import SlabHeat3D.SpatialGridError
import SlabHeat3D.SpatialInputs
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Sq" => Matrix J J ℂ

theorem shift_grid_rows {A : Sq} {K δ : ℝ} (p : 0≤K) (a : PairBound A K)
    (h : 0≤δ) (d : δ≤1) (P : SpatialPolynomial)
    (b : ∀ v,cLength ((A-P.matrix) *ᵥ v)≤2*δ*cLength v) :
    RowHSApprox V A P.matrix (K+2) (Real.sqrt 2*(2*δ)) := by
  have q : 0≤K+2 := by positivity
  refine ⟨q,row_frame_of_pair q (matrix_pair_mono a (by linarith)),
    row_frame_of_pair q (spatial_pair _ _ p a d b),?_⟩
  rw [short_square_gap]
  exact spatial_distance _ _ h b

/-- R9 §3 with two distinct covariance factors, at u and at zero. -/
def shiftOutput (D X Z : SpatialPolynomial) (A : Sq) : Sq :=
  let d : Sq := D.matrix
  let x : Sq := X.matrix
  let z : Sq := Z.matrix
  returnProducts (fun i => (x*d) (.inl i)) (fun i => (z*d) (.inl i))
    (fun i => (A*(d*(x*d))) (.inr i))

def shiftOutputCost (ν K δ : ℝ) :=
  let d := forwardCost ν 1+2
  let x := shortPropagationBound ν+2
  let e := Real.sqrt 2*(2*δ)
  let p := x*d
  let a := d*e+x*e
  let y := K*(d*p)
  let c := (d*p)*0+K*(p*e+d*a)
  144*(3*p^2*p^3*y*a+3*p^3*p^2*y*a+p^3*p^3*c)

theorem shift_output_gap {ν K δ t : ℝ} (hν : 0<ν) (k : 0≤K) {A : Sq} (a : PairBound A K)
    (h : 0≤δ) (d : δ≤1) (ht : 0≤t) (D X Z : SpatialPolynomial)
    (u : ∀ x i j,‖bareSymbol ν x i j-slabSymbol D.terms x i j‖≤δ)
    (v : ∀ x i j,‖lineSymbol ν t x i j-slabSymbol X.terms x i j‖≤δ)
    (w : ∀ x i j,‖lineSymbol ν 0 x i j-slabSymbol Z.terms x i j‖≤δ) :
    hsDistance (periodicOutput ν A t) (shiftOutput D X Z A)≤shiftOutputCost ν K δ := by
  have f := zero_le_one.trans (forward_cost_one (ν:=ν) (zero_le_one : (0:ℝ)≤1))
  have chart := shift_grid_rows (n:=n) (M:=M) f (matrix_pair_of_action (bare_chart_action hν))
    h d D (spatial_grid_error _ _ (bare_chart_multiplier hν) D h u)
  have g : 0≤shortPropagationBound ν := (sq_nonneg _).trans (le_max_left _ _)
  have line (s : ℝ) (p : 0≤s) (C : SpatialPolynomial)
      (b : ∀ x i j,‖lineSymbol ν s x i j-slabSymbol C.terms x i j‖≤δ) :=
    shift_grid_rows (n:=n) (M:=M) g
      (matrix_pair_mono (periodic_two_time_bound hν p) (le_max_right _ _))
      h d C (spatial_grid_error _ _ (periodic_line_action hν s) C h b)
  have b := short_row_mul (line t ht X v) chart
  have z := short_row_mul (line 0 le_rfl Z w) chart
  have y := short_row_mul (row_approx_same V k (row_frame_of_pair k a)) (short_row_mul chart b)
  exact short_output_rows (short_position_rows b) (short_position_rows z) (short_momentum_rows y)

end
end SlabHeat3D
