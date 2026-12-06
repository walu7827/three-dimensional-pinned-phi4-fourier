import SlabHeat3D.TrueForceVariance
import SlabHeat3D.CubicDirection
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
local notation "Y₀" => (I → (Ph →L[ℝ] ℝ))

def trueForceForm (c : Field n M) (Y : Y₀) (x : Ph) :=
  ∑ i,centeredCubic c i x*Y i x

def forceSlope (c : Field n M) (i : I) (x : Ph) := 3*(x.1 i^2-c i)

theorem true_force_growth (c : Field n M) (Y : Y₀) : TG (trueForceForm c Y) := by
  simpa only [trueForceForm,one_mul] using trial_sum_growth univ (fun _ => 1)
    (fun i => (centered_cubic_growth c i).mul (Y i).hasTemperateGrowth)

theorem force_slope_growth (c : Field n M) (i : I) : TG (forceSlope c i) :=
  (Function.HasTemperateGrowth.const 3).mul
    (((phase_position_temperate i).pow 2).sub (Function.HasTemperateGrowth.const _))

private theorem position_dir (i : I) (x v : Ph) :
    fderiv ℝ (fun y : Ph => y.1 i) x v=v.1 i := by
  have h : (fun y : Ph => y.1 i)=⇑(energyLeg 1 (.inl i)) := by
    funext y
    change _=energyChart 1 y (.inl i)
    simp [energyChart]
  rw [h,(energyLeg _ _).hasFDerivAt.fderiv]
  exact (congrFun h v).symm

private theorem slope_dir (c : Field n M) (i : I) (x v : Ph) :
    fderiv ℝ (forceSlope c i) x v=6*x.1 i*v.1 i := by
  have d := (phase_position_temperate i).1.differentiable (by simp) x
  unfold forceSlope
  erw [fderiv_fun_mul (differentiableAt_const _) ((d.pow 2).sub_const _),fderiv_fun_sub (d.pow 2) (differentiableAt_const _),fderiv_fun_pow 2 d]
  simp only [fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,position_dir]
  norm_num
  ring

private theorem cubic_dir (c : Field n M) (i : I) (x v : Ph) :
    fderiv ℝ (centeredCubic c i) x v=forceSlope c i x*v.1 i := by
  have d := (phase_position_temperate i).1.differentiable (by simp) x
  unfold centeredCubic
  rw [position_difference_direction (f:=fun y : Ph => y.1 i^3) ((phase_position_temperate i).pow 3)
    (phase_position_temperate i),fderiv_fun_pow 3 d,position_dir]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,position_dir,forceSlope]
  norm_num
  ring

theorem true_force_first (c : Field n M) (Y : Y₀) (x v : Ph) :
    fderiv ℝ (trueForceForm c Y) x v=
      ∑ i,(forceSlope c i x*v.1 i*Y i x+centeredCubic c i x*Y i v) := by
  have d i := (centered_cubic_growth c i).1.differentiable (by simp) x
  unfold trueForceForm
  erw [fderiv_fun_sum (fun i _ => (d i).mul (Y i).differentiableAt),ContinuousLinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  erw [fderiv_fun_mul (d i) (Y i).differentiableAt,(Y i).hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,cubic_dir]
  ring

/-- The three terms of the R8 Hessian on the original phase space. -/
theorem true_force_second (c : Field n M) (Y : Y₀) (x v w : Ph) :
    fderiv ℝ (fun t => fderiv ℝ (trueForceForm c Y) t v) x w=
      ∑ i,(6*x.1 i*Y i x*v.1 i*w.1 i+
        forceSlope c i x*v.1 i*Y i w+forceSlope c i x*w.1 i*Y i v) := by
  have d i := (centered_cubic_growth c i).1.differentiable (by simp) x
  have h i := (force_slope_growth c i).1.differentiable (by simp) x
  simp_rw [true_force_first]
  erw [fderiv_fun_sum (fun i _ => (((h i).mul_const (v.1 i)).mul (Y i).differentiableAt).add
    ((d i).mul_const (Y i v))),ContinuousLinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  erw [fderiv_fun_add (((h i).mul_const _).mul (Y i).differentiableAt) ((d i).mul_const _),
    fderiv_fun_mul ((h i).mul_const _) (Y i).differentiableAt,
    (Y i).hasFDerivAt.fderiv,fderiv_fun_mul (h i) (differentiableAt_const _),fderiv_fun_mul (d i) (differentiableAt_const _)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    cubic_dir,slope_dir,fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.zero_apply]
  ring

end
end SlabHeat3D
