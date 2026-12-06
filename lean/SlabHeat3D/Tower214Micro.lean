import SlabHeat3D.Tower214Flow
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M l : ℕ} [NeZero M]
local notation "E" => SlotLevel n M l
variable (U : Matrix (Site n M) (Site n M) ℝ) (ε : ℝ) (P Q : RealPoly211) (K : ℕ)
variable (H : SlotLevel n M l 0) (g : ℝ → ℂ)
local notation "A" => drift214 U ε P Q
local notation "Z" => state214 U ε P Q K H g
local notation "D" => fun i => generator214 l K i A

local notation "F" => fun t : ℝ => NormedSpace.exp (t • A)

theorem micro_input214 (hn : 0<n) (r : ℝ) :
    Z 0 r=(n:ℝ)⁻¹ • ∫ t in (0:ℝ)..(n:ℝ)*r,tensor214 (F t) (g (r-t/n) • H) := by
  have nz : (n:ℝ)≠0 := by positivity
  change linearConvolution (D 0) (fun u => g u • H) r=_
  rw [clock214 _ _ hn]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [evolution214,show (n:ℝ)*(t/n)=t by field_simp]
  simp [damping214]

/-- R24 (216) on the microscopic clock. The n in the true rise
cancels the time Jacobian, leaving exactly ε. -/
theorem micro_rise214 (hn : 0<n) (i : ℕ) (r : ℝ) :
    Z (i+1) r=ε • ∫ t in (0:ℝ)..(n:ℝ)*r,
      Real.exp (-damping214 l K (i+1)*t/n) •
        tensor214 (F t) (complexRaise U⁻¹ (Z i (r-t/n))) := by
  have nz : (n:ℝ)≠0 := by positivity
  change linearConvolution (D (i+1)) (fun u => ((n:ℝ)*ε) • complexRaise U⁻¹ (Z i u)) r=_
  rw [clock214 _ _ hn]
  simp only [map_smul,intervalIntegral.integral_smul,smul_smul,inv_mul_cancel_left₀ nz]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [evolution214,show (n:ℝ)*(t/n)=t by field_simp,←mul_div_assoc]

/-- The extension used in (218) vanishes on the entire negative half-line. -/
theorem past_zero214 {B : ℝ} (s : tsupport g ⊆ Ioo 0 B) (i : ℕ) {r : ℝ} (hr : r≤0) :
    Z i r=0 := by
  induction i generalizing r with
  | zero =>
    change linearConvolution (D 0) (fun u => g u • H) r=0
    unfold linearConvolution
    rw [intervalIntegral.integral_symm,neg_eq_zero]
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a:=r) (b:=0) (μ:=volume))
    apply intervalIntegral.integral_congr
    intro t ht
    · rw [uIcc_of_le hr] at ht
      have z : g t=0 := image_eq_zero_of_notMem_tsupport fun h => (not_lt_of_ge ht.2) (s h).1
      simp [z]
  | succ i ih =>
    change linearConvolution (D (i+1)) (fun u => ((n:ℝ)*ε) • complexRaise U⁻¹ (Z i u)) r=0
    unfold linearConvolution
    rw [intervalIntegral.integral_symm,neg_eq_zero]
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a:=r) (b:=0) (μ:=volume))
    apply intervalIntegral.integral_congr
    intro t ht
    · rw [uIcc_of_le hr] at ht
      have q : complexRaise U⁻¹ (0 : E i)=0 :=
        (complexRaiseMap (k:=2*(l+i)+3) U⁻¹).map_zero
      simp [ih ht.2,q]

end
end SlabHeat3D.EulerSum
