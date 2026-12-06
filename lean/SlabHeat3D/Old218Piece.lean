import SlabHeat3D.Down218Time
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
variable {n M l : ℕ} [NeZero M]
variable (U : Matrix (Site n M) (Site n M) ℝ) (ε : ℝ) (P Q : RealPoly211) (K : ℕ)
variable (H : SlotLevel n M l 0) (g : ℝ → ℂ)
local notation "A" => drift214 U ε P Q
local notation "Z" => state214 U ε P Q K H g
local notation "F" => fun t : ℝ => NormedSpace.exp (t • A)

open private average215 from SlabHeat3D.Birth215Rise

/-- The ordered tensor in (216), keeping the three newly created slots
first. The outer symmetrization, signed multiplicity and ε are restored
in piece_state218. -/
def piece218 (i : ℕ) (r : ℝ) : SlotLevel n M l (i+1) :=
  (n:ℝ) • linearConvolution (generator214 l K (i+1) A)
    (fun u => rawRise U⁻¹ (symSlots (Z i u))) r

theorem piece_integral218 (hn : 0<n) (i : ℕ) {r : ℝ} (hr : 0≤r) :
    piece218 U ε P Q K H g i r=
      ∫ t in Icc (0:ℝ) ((n:ℝ)*r),Real.exp (-damping214 l K (i+1)*t/n) •
        tensor214 (F t) (rawRise U⁻¹ (symSlots (Z i (r-t/n)))) := by
  have nz : (n:ℝ)≠0 := by positivity
  rw [piece218,clock214 _ _ hn,smul_smul,mul_inv_cancel₀ nz,one_smul,
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by positivity : 0≤(n:ℝ)*r)]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [evolution214,show (n:ℝ)*(t/n)=t by field_simp,←mul_div_assoc]

theorem piece_state218 (hn : 0<n) (cg : Continuous g) (i : ℕ) {r : ℝ} (hr : 0≤r) :
    Z (i+1) r=ε • (((-(((2*(l+i)+3:ℕ):ℝ)+1):ℝ):ℂ) •
      symSlots (piece218 U ε P Q K H g i r)) := by
  rw [micro_rise214 U ε P Q K H g hn,intervalIntegral.integral_of_le (by positivity : 0≤(n:ℝ)*r),
    ←integral_Icc_eq_integral_Ioc,piece_integral218 U ε P Q K H g hn i hr]
  exact congrArg (ε • ·) (average215 (k:=2*(l+i)+3) U⁻¹ A
    (w:=fun t : ℝ => Real.exp (-damping214 l K (i+1)*t/n)) (by fun_prop)
    (x:=fun t => Z i (r-t/n)) ((state_cont214 U ε P Q K H cg i).comp (by fun_prop)))

private def ordered218 (k : ℕ) :
    ComplexSlots (SlabCoord (Site n M)) (k+1) →L[ℝ] ComplexSlots (SlabCoord (Site n M)) (k+3) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => rawRise U⁻¹ (symSlots x)
    map_add' := by
      intro x y
      rw [show symSlots (x+y)=symSlots x+symSlots y from symMap215.map_add x y]
      funext t
      simp [rawRise,Finset.sum_apply,attachThree,attachLeg,complexMomentumSlice,mul_add,sum_add_distrib]
    map_smul' := by
      intro c x
      rw [show symSlots (c • x)=c • symSlots x from (symMap215.restrictScalars ℝ).map_smul c x]
      funext t
      simp [rawRise,Finset.sum_apply,attachThree,attachLeg,complexMomentumSlice,Complex.real_smul,
        mul_sum,mul_left_comm] }

theorem piece_deriv218 {B : ℝ} {w : ℝ → ℂ} (cw : ContDiff ℝ ∞ w)
    (sw : tsupport w ⊆ Ioo 0 B) (i : ℕ) (t : ℝ) :
    HasDerivAt (piece218 U ε P Q K H w i) (piece218 U ε P Q K H (deriv w) i t) t := by
  let L := ordered218 U (2*(l+i)+3)
  exact (derivative214 (generator214 l K (i+1) A)
    (f:=fun r => L (state214 U ε P Q K H w i r))
    (v:=fun r => L (state214 U ε P Q K H (deriv w) i r))
    (by dsimp only; rw [state_zero214,map_zero])
    (L.continuous.comp (state_cont214 U ε P Q K H (cw.continuous_deriv (by simp)) i))
    (fun r => L.hasFDerivAt.comp_hasDerivAt r (state_deriv218 U ε P Q K H cw sw i r)) t).const_smul (n:ℝ)

end
end SlabHeat3D.EulerSum
