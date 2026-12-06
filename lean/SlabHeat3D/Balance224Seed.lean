import SlabHeat3D.Balance224Rates
import SlabHeat3D.Balance224Quadratic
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

/-- Only the original input bound and the H¹ cost of its time test
enter the constant for layer zero. -/
def seedCost224 (B H : ℝ) (j₀ : ℕ) (w : ℝ → ℂ) :=
  Real.sqrt (∫ r in Icc (0:ℝ) B,(j₀.factorial:ℝ)*H^2*(‖w r‖^2+‖deriv w r‖^2))

private theorem young224 (x y : X) (u : ℝ) :
    0≤energy220 x x*(u*u)+(-2*energy220 x y)*u+energy220 y y := by
  have h : 0 ≤ inner ℝ (u • pack204 x-pack204 y) (u • pack204 x-pack204 y) :=
    real_inner_self_nonneg
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (pack204 x) (pack204 y)] at h
  change 0≤F*inner ℝ _ _*(u*u)+(-2*(F*inner ℝ _ _))*u+F*inner ℝ _ _
  linarith only [mul_nonneg (show 0≤F by positivity) h]

theorem seed224 (ap : 0≤α) {x : ℝ → X} (cx : Continuous x) (dx : Continuous (deriv x))
    (w : ℝ → ℂ) (cw : Continuous w) (dw : Continuous (deriv w))
    {y : X} {H : ℝ} (hy : layerSize y≤H) :
    (∫ r in Icc (0:ℝ) B,work224 α x (fun r => w r • y) (fun r => deriv w r • y) r)≤
      seedCost224 B H (k+1) w*norm222 B α x := by
  rw [mul_comm]
  refine quadratic224 (mass_cont224 α cx dx)
    (work_cont224 α cx dx (cw.smul continuous_const) (dw.smul continuous_const))
    (((cw.norm.pow 2).add (dw.norm.pow 2)).const_mul (F*H^2)) ?_
  intro u r hr
  have bound (z : X) (v : ℂ) :
      0≤Real.exp (-2*α*r)*energy220 z z*(u*u)+
        (-2*(Real.exp (-2*α*r)*energy220 z (v • y)))*u+F*H^2*‖v‖^2 := by
    have h := mul_nonneg (Real.exp_pos (-2*α*r)).le (young224 z (v • y) u)
    rw [energy_self220 (v • y),smul_layer_size] at h
    have e : Real.exp (-2*α*r)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ap hr.1])
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (layer_size_nonneg y) hy 2)
      (by positivity : 0≤F*‖v‖^2)
    have c := mul_le_of_le_one_left (by positivity : 0≤F*(‖v‖*layerSize y)^2) e
    linarith only [h,b,c]
  dsimp only [massRate224,work224]
  linarith only [bound (x r) (w r),bound (deriv x r) (deriv w r)]

end
end SlabHeat3D.EulerSum
