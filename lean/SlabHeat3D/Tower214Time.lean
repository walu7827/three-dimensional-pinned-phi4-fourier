import SlabHeat3D.SlotDrive
import SlabHeat3D.AppellReadMap
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (D : V →L[ℝ] V)

/-- The backward exponential recovers the zero-initial-value convolution. -/
theorem recover214 {y f : ℝ → V} (z : y 0=0) (c : Continuous f)
    (h : ∀ t,HasDerivAt y (D (y t)+f t) t) (t : ℝ) :
    y t=linearConvolution D f t := by
  have d (r : ℝ) : HasDerivAt (fun u => linearProp D (t-u) (y u))
      (linearProp D (t-r) (f r)) r := by
    have a : HasDerivAt (fun u : ℝ => t-u) (-1) r := by
      simpa using (hasDerivAt_id' r).const_sub t
    have b := ((hasDerivAt_exp_smul_const D (t-r)).scomp r a).clm_apply (h r)
    simpa [linearProp,Function.comp_def,ContinuousLinearMap.mul_apply] using b
  have u : Continuous (fun r => linearProp D (t-r) (f r)) :=
    ((linear_prop_continuous D).comp (continuous_const.sub continuous_id')).clm_apply c
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
    (fun r _ => d r) (u.intervalIntegrable _ _)
  simpa only [linearConvolution,sub_self,linear_prop_zero,z,map_zero,sub_zero] using e.symm

/-- Differentiating a layer introduces no initial term when its drive vanishes at zero. -/
theorem derivative214 {f v : ℝ → V} (z : f 0=0) (c : Continuous v)
    (h : ∀ t,HasDerivAt f (v t) t) (t : ℝ) :
    HasDerivAt (linearConvolution D f) (linearConvolution D v t) t := by
  have cf := continuous_iff_continuousAt.mpr fun r => (h r).continuousAt
  have d := propagated_derivative D f cf
  have eq := recover214 D (y:=fun r => D (linearConvolution D f r)+f r)
    (by simp [linearConvolution,z]) c (fun r =>
      ((D.hasFDerivAt.comp_hasDerivAt r (d r)).add (h r))) t
  exact (d t).congr_deriv eq

end

variable {n M l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Mat" => Matrix I I ℝ
local notation "E" => SlotLevel n M l

/-- Every finite prefix uses the same derivative recursion, including its last rise. -/
theorem slot_derivative214 (A : Mat) (ε : ℝ) (D : ∀ i,E i →L[ℝ] E i)
    {f v : ℝ → E 0} (z : f 0=0) (c : Continuous v) (h : ∀ t,HasDerivAt f (v t) t)
    (i : ℕ) (t : ℝ) :
    HasDerivAt (slotState A ε D f i) (slotState A ε D v i t) t := by
  induction i generalizing t with
  | zero => exact derivative214 (D 0) z c h t
  | succ i ih =>
    apply derivative214 (D (i+1)) _ (slot_drive_cont A ε D v c (i+1)) _ t
    · have e := (complexRaiseMap (k:=2*(l+i)+3) A).map_zero
      rw [slot_drive_next,slot_state_initial]
      change ((n:ℝ)*ε) • complexRaiseMap A 0=0
      rw [e,smul_zero]
    · intro r
      let R := ((complexRaiseMap (k:=2*(l+i)+3) A).restrictScalars ℝ).toContinuousLinearMap
      exact (R.hasFDerivAt.comp_hasDerivAt r (ih r)).const_smul ((n:ℝ)*ε)

end
end SlabHeat3D.EulerSum
