import SlabHeat3D.ReturnReadDecay
import SlabHeat3D.ShortRowGap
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
local notation "G" => gibbs n M ν 1 ε
local notation "V" => slabVolume n M

theorem short_half_size (A : Quad) :
    layerSize (halfSlots A)=‖(1/2:ℂ)‖*((Real.sqrt V)⁻¹*rowHS A) := by
  have h : cMass (halfSlots A)=‖(1/2:ℂ)‖^2*rowHS A^2 := by
    rw [cMass,←Equiv.sum_comp (finTwoArrowEquiv J).symm,rowHS,c_length_sq,cMass,mul_sum]
    exact sum_congr rfl fun v _ => (congrArg (· ^ (2:ℕ))
      (norm_mul (1/2:ℂ) (A v.1 v.2))).trans (mul_pow _ _ _)
  unfold layerSize cLength
  rw [h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (row_hs_nonneg _)]
  ring

def shortSourceCost (ν B : ℝ) :=
  Real.sqrt B*Real.sqrt (returnGramCost ν*2)*‖(1/2:ℂ)‖

theorem short_source_cost_nonneg (ν B : ℝ) : 0≤shortSourceCost ν B := by
  unfold shortSourceCost
  positivity

/-- R12 (102),(103) for the error in R13 (115). Keep the original
source up to Bn even if the tested Hessian uses only a short interval. -/
theorem short_read_hs (hn : 0<n) {B : ℝ} (hb : 0≤B) (ξ : ℝ) (A D : Quad) :
    ‖sourceRead ν 1 ε (B*n) ξ (fourthWick W A)-
      sourceRead ν 1 ε (B*n) ξ (fourthWick W D)‖≤shortSourceCost ν B*hsDistance A D := by
  have t : 0≤B*n := by positivity
  have m (K : Quad) : MemLp (fourthWick W K) 2 G :=
    temperate_complex_mem hν unitSpring he (energy_tensor_growth _ _ _)
  have e : fourthWick W A-fourthWick W D=fourthWick W (A-D) := by
    apply sub_eq_iff_eq_add.mpr
    rw [←fourth_wick_add,sub_add_cancel]
  rw [←source_read_sub hν unitSpring he hn ξ t (m A) (m D),e]
  unfold fourthWick
  rw [return_change_center hν he hs hn t]
  have s : Real.sqrt (B*n/((n:ℝ)+1))≤Real.sqrt B :=
    Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr (by linarith))
  refine (source_read_bound hν unitSpring he hn ξ t
    (temperate_complex_mem hν unitSpring he (energy_tensor_growth _ _ _))).trans ?_
  refine (mul_le_mul s (Real.sqrt_le_sqrt (return_quadratic_power hν he hs _))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  have p : 0≤returnGramCost ν := (Real.exp_pos _).le
  rw [←mul_assoc (returnGramCost ν),Real.sqrt_mul (by positivity : 0≤returnGramCost ν*2),
    Real.sqrt_sq (layer_size_nonneg _),short_half_size,hs_distance_formula]
  change _=shortSourceCost ν B*((Real.sqrt V)⁻¹*rowHS (A-D))
  unfold shortSourceCost
  ring

end
end SlabHeat3D
