import SlabHeat3D.Crossing229Derivative
import SlabHeat3D.Crossing233Read
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ

def impulse229 (o : BathPort M) : Phase n M := (0,Pi.single (heatSite o) 1)
def signal229 (V : Mat) (o : BathPort M) (t : ℝ) :=
  hartreeState V V⁻¹ t (impulse229 o)

theorem impulse_chart229 (V : Mat) (o : BathPort M) :
    energyChart V (impulse229 o)=Pi.single (portLeg n o) 1 := by
  funext i
  cases i <;> simp [energyChart,impulse229,portLeg,Pi.single_apply]

theorem signal_face229 (V : Mat) (o b : BathPort M) (t : ℝ) :
    (signal229 V o t).2 (heatSite b)=fullFaceTrace V t (portLeg n o) b := by
  have h := congrFun (full_face_action V t (energyChart V (impulse229 o))) b
  change readPorts (oneStateFlow V t (energyChart V (impulse229 o))) b=_
  rw [←h,impulse_chart229]
  simp [traceSum,Pi.single_apply,ite_mul]

theorem signal_power229 (hn : 0<n) (V : Mat) (o : BathPort M) (t : ℝ) :
    (power229 (signal229 V o t).2:ℂ)=
      faceTimeHessian V t (portLeg n o) (portLeg n o)/2 := by
  rw [power_ports229 hn,faceTimeHessian,signed_ports_pair]
  simp_rw [←signal_face229]
  conv_rhs => rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [heatSite,pow_two,sub_eq_neg_add]

def impulseSum229 (V : Mat) (F : Field n M → Field n M → ℝ) (t : ℝ) :=
  ∑ o : BathPort M,faceSign o*(F (signal229 V o t).1 (signal229 V o t).2:ℂ)

theorem signal_zero229 (V : Mat) (o : BathPort M) : signal229 V o 0=impulse229 o := by
  simp only [signal229,hartreeState,oneStateFlow,zero_smul,NormedSpace.exp_zero]
  change (V⁻¹ *ᵥ (V *ᵥ (0 : Field n M)),(impulse229 (n:=n) o).2)=_
  rw [mulVec_zero,mulVec_zero]
  rfl

theorem impulse_initial229 (hn : 0<n) (ν ε : ℝ) (v : Field n M) (o : BathPort M) :
    faceSign o*(storage229 ν ε v (impulse229 (n:=n) o).1 (impulse229 o).2:ℂ)=1/4 := by
  have hn' : (n:ℝ)≠0 := by positivity
  rcases o with ⟨b,a⟩
  cases b <;> simp [impulse229,storage229,potential229,Pi.single_apply,ite_pow,
    mul_ite,faceSign,heatSite,left,right,weight229,hn'] <;> norm_num

end
end SlabHeat3D
