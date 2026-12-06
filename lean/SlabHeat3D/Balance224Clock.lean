import SlabHeat3D.Transfer223Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "X" => ComplexSlots J (k+1)
local notation "F" => (Nat.factorial (k+1):ℝ)
variable {B ν ε ℓ : ℝ}
variable (p : 0<ν) {α δ : ℝ}
open scoped Interval

theorem weight_cont224 (a : ℝ) : Continuous (fun r : ℝ => Real.exp (-2*a*r)) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id')

/-- Keep the final boundary energy with its sign. This is used for
both the state and its derivative. -/
theorem clock224 (hb : 0≤B) {x : ℝ → X} (z : x 0=0)
    (d : ∀ r,DifferentiableAt ℝ x r) (cd : Continuous (deriv x)) (a : ℝ) :
    0≤∫ r in Icc (0:ℝ) B,Real.exp (-2*a*r)*
      (energy220 (x r) (deriv x r)-a*energy220 (x r) (x r)) := by
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun r => (d r).continuousAt
  let f := fun r => Real.exp (-2*a*r)*(F*‖pack204 (x r)‖^2)/2
  let g := fun r => Real.exp (-2*a*r)*(energy220 (x r) (deriv x r)-a*energy220 (x r) (x r))
  have c : Continuous g := (weight_cont224 a).mul ((continuous_energy223 cx cd).sub
    ((continuous_energy223 cx cx).const_mul _))
  have h (r) : HasDerivAt f (g r) r := by
    have u := (pack204.hasFDerivAt.comp_hasDerivAt r (d r).hasDerivAt).norm_sq
    have v := ((hasDerivAt_id' r).const_mul (-2*a)).exp
    apply ((v.mul (u.const_mul F)).div_const 2).congr_deriv
    dsimp only [g,Function.comp_apply]
    rw [energy_self220,←pack_norm204]
    change _=Real.exp _*(F*inner ℝ _ _-_)
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=B)
    (fun r _ => h r) (c.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hb,←integral_Icc_eq_integral_Ioc] at e
  change 0≤∫ r in Icc (0:ℝ) B,g r
  rw [e,show f 0=0 by simp [f,z],sub_zero]
  unfold f
  positivity

end
end SlabHeat3D.EulerSum
