import SlabHeat3D.Leg202Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "G" => Matrix J J ℝ
local notation "P" => propMatrix192

/-- Sum over every possible marked leg. It is real linear in the matrix. -/
def slots203 (x : X) : G →ₗ[ℝ] X where
  toFun D := ∑ h,leg194 D h x
  map_add' D E := by
    funext v
    simp only [sum_apply,leg194,Matrix.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib,Pi.add_apply]
  map_smul' c D := by
    funext v
    simp only [sum_apply,leg194,Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,
      Complex.ofReal_mul,Complex.real_smul,mul_sum,mul_assoc]

theorem compose203 (D E : G) (h : Fin (k+1)) (x : X) :
    leg194 (D*E) h x=leg194 D h (leg194 E h x) := by
  funext v
  simp only [leg194,Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,
    sum_mul,mul_sum,Function.update_self,Function.update_idem,mul_assoc]
  rw [sum_comm]

def returnMatrix203 (A : Mat) (t : ℝ) := kernel197 A t true*(P A t)ᵀ

/-- R23 (203) with the exact crossing cutoff. -/
def localMatrix203 (A : Mat) (B : ℝ) : G :=
  (6:ℝ) • kernel197 A 0 false-
    (6:ℝ) • (∫ t in Icc (0:ℝ) ((B+1)*n),returnMatrix203 A t)

theorem static203 (A : Mat) (x : X) :
    action197 A 0 false x=slots203 x (kernel197 A 0 false) := by
  have r (h : Fin (k+1)) : rest202 A 0 h x=x := by
    funext v
    rw [rest202,propagate_zero,Fin.insertNth_removeNth,Function.update_eq_self]
  simp only [action197,LinearMap.sum_apply,factor197_202,r]
  rfl

theorem kernel_cont203 (A : Mat) (i j : J) :
    Continuous (fun t => kernel197 A t true i j) := by
  have c (v : Site n M) : Continuous (fun t => oneCoefficientFlow A t (energyPositionRow A⁻¹ v)) :=
    continuous_iff_continuousAt.mpr fun t => (one_coefficient_flow_derivative A _ t).continuousAt
  simp only [kernel_entry197,positionReading,dotProduct]
  fun_prop

theorem return_cont203 (A : Mat) : Continuous (returnMatrix203 A) := by
  apply Continuous.mul (continuous_matrix (kernel_cont203 A))
  exact continuous_matrix fun i j => coefficient_cont A j i

theorem action_cont203 (A : Mat) (x : X) : Continuous (fun t => action197 A t true x) := by
  have c := kernel_cont203 A
  have d (h : Fin (k+1)) (v : Fin (k+1) → J) : Continuous (fun t => rest202 A t h x v) :=
    propagate_continuous A _ _
  simp only [action197,LinearMap.sum_apply,factor197_202]
  apply continuous_pi; intro v
  simp only [sum_apply,leg194]
  fun_prop

end
end SlabHeat3D.EulerSum
