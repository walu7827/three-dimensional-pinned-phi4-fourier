import SlabHeat3D.BareForceFlow
import SlabHeat3D.BareCrossProjection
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
local notation "Ph" => Phase n M
local notation "aRow" => (fun i : I => energyTestRow U (siteTestRow i))

def bareSecondForce (ν : ℝ) (f : PacketPoint → ℂ) (X t : ℝ) : Ph → ℂ :=
  hartreePerturbation (bareVariance ν) (fun x => bareForce ν f X (bareState ν t x))

theorem bare_flow_momentum (hν : 0<ν) (f : PacketPoint → ℂ) (X t : ℝ) (l : I) (x : Ph) :
    let A : Sq := bareBranchBoard f X
    let p := barePositionAt (n:=n) (M:=M) ν t
    let q := bareUnitAt (n:=n) (M:=M) ν t
    fderiv ℝ (fun y => bareForce ν f X (bareState ν t y)) x (momentumDirection l)=
      ∑ i,∑ b,(-A (.inr i) b)*((3*p i (.inr l)*fourthTriple U (p i) (q b) x+
        q b (.inr l)*fourthTriple U (p i) (p i) x:ℝ):ℂ) := by
  intro A p q
  let F := fun i b (y : Ph) => (returnFourth U (p i) (q b) y:ℂ)
  have d (i b) : DifferentiableAt ℝ (F i b) x :=
    Complex.ofRealCLM.differentiableAt.comp x
      ((bare_momentum_step U (p i) (q b) l).growth.1.differentiable (by simp) x)
  have w (i b) := (d i b).hasFDerivAt.const_mul (-A (.inr i) b)
  have e : (fun y : Ph => bareForce ν f X (bareState ν t y))=
      fun y => ∑ i,∑ b,(-A (.inr i) b)*F i b y :=
    funext fun y => (bare_force_flow hν f X t y).trans (bare_force_tensor_read _ _ _ _ y)
  rw [e,(HasFDerivAt.fun_sum (u:=univ) (fun i _ =>
    HasFDerivAt.fun_sum (u:=univ) (fun b _ => w i b))).fderiv]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun b _ =>
    congrArg ((-A (.inr i) b)*·) (fourth_complex_step (bare_momentum_step U (p i) (q b) l) x)

/-- Both minus signs cancel before the quadratic projection. -/
theorem bare_second_force (hν : 0<ν) (f : PacketPoint → ℂ) (X t : ℝ) :
    (bareSecondForce ν f X t : Ph → ℂ)=bareCrossRead U (bareBranchBoard f X)
      (barePositionAt ν t) (bareUnitAt ν t) aRow := by
  funext x
  simp only [bareSecondForce,hartreePerturbation,bare_flow_momentum hν,bareCrossRead,
    Finset.sum_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro l _
  rw [fourthCube,bare_position_read hν,bare_position_variance hν]
  unfold bareVariance
  push_cast
  ring

end
end SlabHeat3D
