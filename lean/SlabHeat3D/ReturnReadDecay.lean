import SlabHeat3D.ReturnCenter
import SlabHeat3D.ReturnQuadraticPower
import SlabHeat3D.ReturnWindow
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
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs

def returnReadFactor (ν B : ℝ) :=
  Real.sqrt B * Real.sqrt (returnGramCost ν*2) * Real.sqrt 2 * ‖(1/2:ℂ)‖

theorem return_read_factor_nonneg (ν B : ℝ) : 0≤returnReadFactor ν B := by
  unfold returnReadFactor
  positivity

/-- (102) and the centered quadratic bound used from (103).
The volume cancels against the row square sum in quadratic_matrix_size. -/
theorem return_read_matrix (hn : 0<n) {B D : ℝ} (hb : 0≤B) (d : 0≤D)
    {A : Quad} (a : PairBound A D) (ξ : ℝ) :
    ‖sourceRead ν 1 ε (B*n) ξ (fourthWick W A)‖≤returnReadFactor ν B*D := by
  have v : 0≤B*n := by positivity
  have p : 0≤returnGramCost ν := (Real.exp_pos _).le
  have k := mul_nonneg (norm_nonneg (1/2:ℂ)) d
  have z : layerSize (halfSlots A)≤Real.sqrt 2*(‖(1/2:ℂ)‖*D) :=
    quadratic_matrix_size _ k (input_row_mass k (input_pair_scale a (1/2)))
  have s : Real.sqrt (B*n/((n:ℝ)+1))≤Real.sqrt B := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by positivity : 0<(n:ℝ)+1)]
    linarith
  unfold fourthWick
  rw [return_change_center hν he hs hn v]
  refine (source_read_bound hν unitSpring he hn ξ v
    (temperate_complex_mem hν unitSpring he (energy_tensor_growth _ _ _))).trans ?_
  refine (mul_le_mul s (Real.sqrt_le_sqrt (return_quadratic_power hν he hs _))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
  rw [←mul_assoc (returnGramCost ν),Real.sqrt_mul (by positivity : 0≤returnGramCost ν*2),
    Real.sqrt_sq (layer_size_nonneg _),←mul_assoc]
  exact (mul_le_mul_of_nonneg_left z (by positivity :
    0≤Real.sqrt B*Real.sqrt (returnGramCost ν*2))).trans_eq (by unfold returnReadFactor; ring)

end
end SlabHeat3D
