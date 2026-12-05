import SlabHeat3D.BareCrossProjection
import SlabHeat3D.BareForceFlow
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M] {ν : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ
local notation "U" => bareRoot ν n M
local notation "aRow" => (fun i : I => energyTestRow U (siteTestRow i))

local notation "D" => complexChart U

omit [NeZero M] in
theorem bare_complex_chart (V : Matrix I I ℝ) :
    complexChart V=complexStiffness (shortChart V) := by
  ext a b
  exact congrArg Complex.ofReal (short_chart_entry V a b).symm

/-- In the energy chart the same two-time covariance used for the
original short approximation gives undamped propagation. -/
theorem bare_two_time_rotation (hν : 0<ν) (t : ℝ) :
    D*(periodicTwoTime ν t*D)=complexStiffness (bareRotation ν t) := by
  have e : shortChart (barePeriodic ν n M)⁻¹*shortChart U=shortChart U⁻¹ := by
    rw [short_chart_mul,←bare_root_square hν,Matrix.mul_inv_rev,Matrix.mul_assoc,
      (bare_inverse_id hν).1,mul_one]
  rw [periodicTwoTime,bare_complex_chart,←short_complex_mul,←short_complex_mul,shortCov,
    Matrix.mul_assoc,e,bareRotation,Matrix.mul_assoc]

theorem bare_two_time_position (hν : 0<ν) (t : ℝ) (i : I) (j : J) :
    (periodicTwoTime ν t*D : Sq) (.inl i) j=(barePositionAt ν t i j:ℂ) := by
  have e := congrArg (fun A => complexChart U⁻¹*A) (bare_two_time_rotation (n:=n) (M:=M) hν t)
  dsimp only at e
  rw [←Matrix.mul_assoc,short_chart_cancel _ _ (bare_inverse_id hν).1,one_mul] at e
  rw [e,Matrix.mul_apply,barePositionAt,bareLeg,mulVec_transpose,vecMul,dotProduct,Complex.ofReal_sum]
  apply sum_congr rfl
  intro a _
  have h := bare_position_entry (ν:=ν) i a
  dsimp only at h
  rw [h,Complex.ofReal_mul]
  rfl

theorem bare_periodic_output (hν : 0<ν) (A : Sq) (t : ℝ) :
    bareCrossMatrix A (barePositionAt ν t) (bareUnitAt ν t) aRow=periodicOutput ν A t := by
  have z (i : I) : barePositionAt ν 0 i=aRow i := by
    rw [barePositionAt,bareLeg,bare_rotation_zero hν,transpose_one,one_mulVec]
  rw [bare_cross_products,periodicOutput,shortBoard,bare_two_time_rotation hν]
  congr 1
  · exact funext fun i => funext fun j => (bare_two_time_position hν t i j).symm
  · exact funext fun i => funext fun j => by rw [bare_two_time_position hν,z]
  · funext i j
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro b _
    rw [bareUnitAt,bareLeg,mulVec_single_one,mul_comm]
    rfl

end
end SlabHeat3D
