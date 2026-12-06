import SlabHeat3D.Transfer44Inputs
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
local notation "Vol" => slabVolume n M

def inverseComparison44 (ν : ℝ) : Mat :=
  periodicTwoTime ν 0*complexChart (bareRoot ν n M)

def inverseBound44 (ν : ℝ) := shortPropagationBound ν*forwardCost ν 1

theorem inverseBound44_nonneg (ν : ℝ) : 0 ≤ inverseBound44 ν :=
  mul_nonneg ((sq_nonneg _).trans (le_max_left _ _))
    (zero_le_one.trans (forward_cost_one zero_le_one))

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

/-- At time zero the native covariance times the forward chart is
exactly the inverse chart, including the momentum identity. -/
theorem inverse44_zero :
    nativeTwoTime U (physicalHartree n M p zero_le_one a s)⁻¹ 0*complexChart U=complexChart U⁻¹ := by
  have z : evolutionMatrix U 0=1 := by
    ext i j : 1
    simp [evolutionMatrix,coefficient_entry_zero,Matrix.one_apply,eq_comm,apply_ite]
  rw [native_two_time_chart p a s,z,one_mul,Matrix.mul_assoc,
    short_chart_cancel _ _ (physical_energy_root_inverse p zero_le_one a s).1,mul_one]

theorem inverse44_compare :
    RowHSApprox Vol (complexChart U⁻¹) (inverseComparison44 ν) (inverseBound44 ν)
      (forwardCost ν 1*(shortCovarianceCost ν*(1+0)*(ε+Real.sqrt (1/((n:ℝ)+1))))+
        shortPropagationBound ν*hsDistance (complexChart U) (complexChart (bareRoot ν n M))) := by
  have k : 0≤shortPropagationBound ν := (sq_nonneg _).trans (le_max_left _ _)
  have l := zero_le_one.trans (forward_cost_one (ν:=ν) (zero_le_one : (0:ℝ)≤1))
  rw [←inverse44_zero p a s]
  apply short_row_mul
  · refine ⟨k,row_frame_of_pair k (matrix_pair_mono (native_two_time_bound p a s le_rfl)
      (le_max_left _ _)),row_frame_of_pair k (matrix_pair_mono (periodic_two_time_bound p le_rfl)
      (le_max_right _ _)),?_⟩
    rw [short_square_gap]
    exact short_covariance_distance p a s le_rfl
  · exact ⟨l,row_frame_of_pair l (matrix_pair_of_action (hartree_chart_action p a s)),
      row_frame_of_pair l (matrix_pair_of_action (bare_chart_action p)),(short_square_gap _ _).le⟩

/-- Periodic symbol of the same product, before taking a finite
translation approximation. Both factors are evaluated on the same grid. -/
def inverseSymbol44 (ν : ℝ) (x : PacketPoint) (i j : Bool) :=
  ∑ b,lineSymbol ν 0 x i b*bareSymbol ν x b j

include p in
theorem inverse44_grid (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :
    gridPair (inverseComparison44 ν *ᵥ v) k i=
      ∑ j,inverseSymbol44 ν (gridPoint 0 k) i j*gridPair v k j := by
  rw [inverseComparison44,←Matrix.mulVec_mulVec,periodic_line_action p]
  have e (b) : gridPair (complexChart (bareRoot ν n M) *ᵥ v) k b=
      ∑ j,bareSymbol ν (gridPoint 0 k) b j*gridPair v k j := bare_chart_multiplier p v k b
  simp_rw [e,inverseSymbol44,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

end
end SlabHeat3D.EulerSum
