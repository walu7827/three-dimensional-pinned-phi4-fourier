import SlabHeat3D.BareNormalPair
import SlabHeat3D.BareFixedPosition
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Sq" => Matrix J J ℂ
local notation "Z" => EuclideanSpace ℝ J
local notation "γ" => energyNormal J

def normalWickPair (A B : Sq) :=
  (∫ z : Z,wickTwo A (fun i => z i)*wickTwo B (fun i => z i) ∂γ)/(slabVolume n M:ℂ)

/-- Each quadratic has a half. Keep both cross contractions since the
finite approximating polynomial need not be exactly transpose symmetric. -/
theorem normal_wick_trace (A B : Sq) :
    normalWickPair A B=(1/4:ℂ)*(perSiteTrace (A*B)+perSiteTrace (A*Bᵀ)) := by
  let f := fun i j (z : Z) => A i j*((normalEntry i j z:ℂ)*wickTwo B (fun b => z b))
  have p (i j) : Integrable (f i j) γ := (normal_wick_entry B i j).1.const_mul _
  have e (z : Z) : wickTwo A (fun i => z i)*wickTwo B (fun i => z i)=
      (1/2:ℂ)*∑ i,∑ j,f i j z := by
    rw [normal_wick_expand,mul_assoc]
    simp only [sum_mul,f,mul_assoc]
  unfold normalWickPair
  simp_rw [e]
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => p i j))]
  simp_rw [integral_finset_sum _ (fun j _ => p _ j)]
  simp only [f,integral_const_mul,(normal_wick_entry B _ _).2,perSiteTrace,
    Matrix.mul_apply,Matrix.transpose_apply]
  simp_rw [mul_left_comm (A _ _) (1/2:ℂ),←mul_sum]
  simp only [mul_add,sum_add_distrib]
  ring

end
end SlabHeat3D
