import SlabHeat3D.Tower214Tensor
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "E" => SlotLevel n M l

/-- The damped homogeneous evolution on the macroscopic clock. -/
theorem evolution214 (A : G) (K i : ℕ) (x : E i) (t : ℝ) :
    linearProp (generator214 l K i A) t x =
      Real.exp (-damping214 l K i*t) • tensor214 (NormedSpace.exp (((n:ℝ)*t) • A)) x := by
  let D := generator214 l K i A
  let s := damping214 l K i
  let Y := fun u : ℝ => tensor214 (NormedSpace.exp (((n:ℝ)*u) • A)) x
  let w := fun u : ℝ => Real.exp (-s*u) • Y u
  have d (u : ℝ) : HasDerivAt w (D (w u)) u := by
    have h : HasDerivAt Y ((n:ℝ) • grade214 A (2*(l+i)+3) (Y u)) u :=
      (tensor_derivative214 A x ((n:ℝ)*u)).scomp u (by simpa using (hasDerivAt_id' u).const_mul (n:ℝ))
    have e : HasDerivAt (fun r => -s*r) (-s) u := by
      simpa using (hasDerivAt_id' u).const_mul (-s)
    apply (e.exp.smul h).congr_deriv
    change _=(n:ℝ) • grade214 A _ (Real.exp (-s*u) • Y u) - s • (Real.exp (-s*u) • Y u)
    rw [map_smul]
    module
  have c (u : ℝ) : HasDerivAt (fun r => linearProp D (t-r) (w r)) 0 u := by
    have e : HasDerivAt (fun r : ℝ => t-r) (-1) u := by simpa using (hasDerivAt_id' u).const_sub t
    have h := ((hasDerivAt_exp_smul_const D (t-u)).scomp u e).clm_apply (d u)
    simpa [linearProp,Function.comp_def,ContinuousLinearMap.mul_apply] using h
  have eq := is_const_of_deriv_eq_zero (fun u => (c u).differentiableAt) (fun u => (c u).deriv) 0 t
  have z : w 0=x := by
    simp only [w,Y,mul_zero,Real.exp_zero,one_smul]
    exact tensor_zero214 A x
  rw [sub_zero,z,sub_self,linear_prop_zero] at eq
  exact eq

/-- Reverse the integration variable and change to microscopic time. -/
theorem clock214 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (D : V →L[ℝ] V) (f : ℝ → V) (hn : 0<n) (r : ℝ) :
    linearConvolution D f r=(n:ℝ)⁻¹ •
      ∫ t in (0:ℝ)..(n:ℝ)*r,linearProp D (t/n) (f (r-t/n)) := by
  have nz : (n:ℝ)≠0 := by positivity
  have h := intervalIntegral.integral_comp_div (a:=0) (b:=(n:ℝ)*r)
    (fun t => linearProp D t (f (r-t))) nz
  rw [zero_div,mul_div_cancel_left₀ _ nz] at h
  rw [h,inv_smul_smul₀ nz]
  have e := intervalIntegral.integral_comp_sub_left (a:=0) (b:=r)
    (fun t => linearProp D t (f (r-t))) r
  simp only [sub_sub_cancel,sub_self,sub_zero] at e
  exact e

end
end SlabHeat3D.EulerSum
