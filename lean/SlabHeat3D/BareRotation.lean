import SlabHeat3D.BarePositionRow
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
local notation "U" => bareRoot ν n M
local notation "Ph" => Phase n M

local notation "R" => Matrix J J ℝ

/-- Physical evolution P_s^0 in (77). The friction vector vanishes. -/
def bareState (ν t : ℝ) (x : Ph) : Ph :=
  decodeEnergy 1 (shortProp (shortDrift (barePeriodic ν n M) 0) t *ᵥ energyChart 1 x)

def bareRotation (ν t : ℝ) : R :=
  shortChart (bareRoot ν n M)*shortProp (shortDrift (barePeriodic ν n M) 0) t*
    shortChart (bareRoot ν n M)⁻¹

theorem bare_rotation_chart (hν : 0<ν) (t : ℝ) (x : Ph) :
    energyChart U (bareState ν t x)=bareRotation ν t *ᵥ energyChart U x := by
  have e : shortChart U⁻¹ *ᵥ energyChart U x=energyChart 1 x := by
    funext b
    cases b with
    | inl i =>
      rw [short_chart_q]
      change (U⁻¹ *ᵥ (U *ᵥ x.1)) i=((1 : Matrix I I ℝ) *ᵥ x.1) i
      rw [mulVec_mulVec,(bare_inverse_id hν).1,one_mulVec]
    | inr i => exact short_chart_p _ _ _
  rw [bareRotation,←mulVec_mulVec,e,←mulVec_mulVec,bareState]
  generalize shortProp _ t *ᵥ energyChart 1 x=y
  funext b
  cases b with
  | inl i => rw [short_chart_q]; simp [energyChart,decodeEnergy]
  | inr i => exact (short_chart_p U y i).symm

theorem bare_rotation_zero (hν : 0<ν) : (bareRotation ν 0 : R)=1 := by
  rw [bareRotation,short_prop_zero,mul_one]
  exact (short_chart_inverse U (bare_root_positive hν)).1

def bareSpin (ν : ℝ) : R :=
  Matrix.fromBlocks 0 (bareRoot ν n M) (-(bareRoot ν n M)) 0

theorem bare_spin_skew (hν : 0<ν) : (bareSpin ν : R)ᵀ= -bareSpin ν := by
  have e : Uᵀ=U := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (bare_root_positive hν).isHermitian.eq
  have h (i j) : U j i=U i j := congrFun (congrFun e i) j
  ext i j
  cases i <;> cases j <;> simp [bareSpin,h]

theorem bare_rotation_deriv (hν : 0<ν) (x : J → ℝ) (t : ℝ) :
    HasDerivAt (fun s => bareRotation ν s *ᵥ x)
      (bareSpin ν *ᵥ (bareRotation ν t *ᵥ x)) t := by
  have e : shortChart U*shortDrift (barePeriodic ν n M) 0=bareSpin ν*shortChart U := by
    simp [shortChart,shortDrift,bareSpin,Matrix.fromBlocks_multiply,bare_root_square hν]
  have h := (shortChart U).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (short_prop_deriv (shortDrift (barePeriodic ν n M) 0) (shortChart U⁻¹ *ᵥ x) t)
  simp only [bareRotation,←mulVec_mulVec]
  rw [show ∀ y : J → ℝ,bareSpin ν *ᵥ (shortChart U *ᵥ y)=shortChart U *ᵥ (shortDrift (barePeriodic ν n M) 0 *ᵥ y) from
    fun y => by rw [mulVec_mulVec,←e,mulVec_mulVec]]
  exact h

end
end SlabHeat3D
