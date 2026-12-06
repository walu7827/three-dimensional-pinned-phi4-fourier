import SlabHeat3D.Band204Difference
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "G" => Matrix J J ℝ
local notation "P" => propMatrix192
local notation "Vol" => slabVolume n M
open Matrix
local notation "Y" => EuclideanSpace ℂ (Fin (k+1) → J)

def mark204 (h : Fin (k+1)) (x : X) : G →ₗ[ℝ] X where
  toFun A := leg194 A h x
  map_add' A B := by
    funext v
    simp only [leg194,Matrix.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib,Pi.add_apply]
  map_smul' c A := by
    funext v
    simp only [leg194,Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,
      Complex.ofReal_mul,Complex.real_smul,mul_sum,mul_assoc]

theorem one204 (h : Fin (k+1)) (x : X) : leg194 1 h x=x := by
  funext v
  unfold leg194
  rw [sum_eq_single (v h)]
  · simp
  · intro i _ hne
    simp [Ne.symm hne]
  · simp

def pack204 : X →L[ℝ] Y := (Real.sqrt Vol)⁻¹ • asEuclidean

theorem pack_norm204 (x : X) : ‖pack204 x‖=layerSize x := by
  simp only [pack204,ContinuousLinearMap.smul_apply,norm_smul,as_euclidean_norm,layerSize,
    Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),div_eq_inv_mul]

theorem pack_adj204 (A : G) (h : Fin (k+1)) (x y : X) :
    inner ℝ (pack204 x) (pack204 (leg194 Aᵀ h y)) =
      inner ℝ (pack204 (leg194 A h x)) (pack204 y) := by
  rw [real_inner_comm,real_inner_comm (pack204 y)]
  simp only [pack204,ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
  congr 1
  congr 1
  rw [PiLp.inner_apply,PiLp.inner_apply]
  have e := congrArg Complex.re (adjoint202 A h x y)
  rw [Complex.re_sum,Complex.re_sum] at e
  exact e

theorem prop_deriv204 (A : Mat) (t : ℝ) :
    HasDerivAt (P A) ((energyDriftMatrix A)ᵀ*P A t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  exact coefficient_entry_deriv A t i

theorem prop_zero204 (A : Mat) : P A 0=1 := by
  ext i j
  exact coefficient_entry_zero A i j

theorem leg_deriv204 (A : Mat) (L : G) (h : Fin (k+1)) (x : X) (t : ℝ) :
    HasDerivAt (fun u => pack204 (leg194 (L*P A u) h x))
      (pack204 (leg194 (L*(energyDriftMatrix A)ᵀ*P A t) h x)) t := by
  rw [mul_assoc]
  exact (pack204.comp (mark204 h x).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t
    ((prop_deriv204 A t).const_mul L)

end
end SlabHeat3D.EulerSum
