import SlabHeat3D.NativeTwoTime
import SlabHeat3D.PairOperator
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Sq" => Matrix J J ℂ

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

/-- E(t) in the original position and momentum coordinates, evaluated
on the original basis column. No covariance is included in this matrix. -/
def physicalEvolution (W : Root) (t : ℝ) : Sq :=
  fun i j => (energyChart 1 (hartreeState W W⁻¹ t (nativeColumn j)) i:ℂ)

theorem physical_evolution_chart (W : Root) (t : ℝ) :
    physicalEvolution W t=complexChart W⁻¹*(evolutionMatrix W t*complexChart W) := by
  ext a b : 1
  let y := oneStateFlow W t (energyChart W (nativeColumn b))
  have e (i : J) : (evolutionMatrix W t*complexChart W) i b=(y i:ℂ) := by
    unfold y
    rw [←slab_evolution_real,native_column_chart,Matrix.mul_apply]
    exact sum_congr rfl fun j _ => mul_comm _ _
  rw [Matrix.mul_apply]
  simp_rw [e]
  simp only [complexChart,←Complex.ofReal_mul,←Complex.ofReal_sum,physicalEvolution,hartreeState]
  cases a with
  | inl i => rw [chart_entry_left]; simp [energyChart,y]
  | inr i => rw [chart_entry_right]; rfl

def evolutionCost (ν : ℝ) := (1+1/ν)*(1*forwardCost ν 1)

/-- The inverse chart, the contractive energy flow, and the forward
chart give one bound for every nonnegative time. -/
theorem physical_evolution_bound {t : ℝ} (ht : 0≤t) :
    ‖energyOp (physicalEvolution U t)‖≤evolutionCost ν := by
  have p : 0≤1+1/ν := by positivity
  have q : 0≤forwardCost ν 1 := zero_le_one.trans (forward_cost_one zero_le_one)
  have a : ‖energyOp (complexChart U⁻¹)‖≤1+1/ν :=
    energy_op_bound _ p fun z => coeff_of_square p
      (array_bound_complex (inverse_chart_bound hν zero_le_one he hs) z)
  have b : ‖energyOp (complexChart U)‖≤forwardCost ν 1 :=
    energy_op_bound _ q fun z => coeff_of_square q
      (array_bound_complex (physical_chart_bound hν zero_le_one he hs) z)
  have d : ‖energyOp (evolutionMatrix U t)‖≤1 :=
    energy_op_bound _ zero_le_one fun z =>
      transpose_coeff_bound zero_le_one (coefficient_array_contract hν zero_le_one he hs ht) z
  rw [physical_evolution_chart]
  exact op_product a (op_product d b)

end
end SlabHeat3D.EulerSum
