import SlabHeat3D.Limit222Energy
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
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
variable {B : ℝ}
local notation "X" => ComplexSlots J (k+1)

variable {α ℓ : ℝ}
local notation "j" => ((k+1:ℕ):ℝ)
local notation "f₀" => (Nat.factorial (k+1):ℝ)

theorem norm_bound222 (hb : 0≤B) (ap : 0≤α) {x : ℝ → X} {d : ℝ} (dp : 0≤d)
    (h : ∀ r ∈ Icc (0:ℝ) B,layerSize (x r)≤d ∧ layerSize (deriv x r)≤d) :
    norm222 B α x≤timeFactor218 B (k+1)*d := by
  have e : |mass222 B α x|≤f₀*(d^2+d^2)*B := by
    have b := norm_setIntegral_le_of_norm_le_const (μ:=volume)
      (s:=Icc (0:ℝ) B) (f:=fun r => Real.exp (-2*α*r)*(energy220 (x r) (x r)+energy220 (deriv x r) (deriv x r)))
      (C:=f₀*(d^2+d^2)) (isCompact_Icc.measure_lt_top (μ:=volume))
    rw [Real.volume_real_Icc,sub_zero,max_eq_left hb] at b
    rw [mass222,←Real.norm_eq_abs]
    apply b
    intro r hr
    dsimp only
    rw [energy_self220,energy_self220,Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ap hr.1]))).trans ?_
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ (layer_size_nonneg _) (h r hr).1 2)
      (pow_le_pow_left₀ (layer_size_nonneg _) (h r hr).2 2)) (by positivity)
  rw [norm222,timeFactor218,←Real.sqrt_sq dp,←Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (((le_abs_self _).trans e).trans_eq (by ring))

include p in
/-- Boundedness for extraction only. Use the real part identity from
(220) without spending this bound in the final constant of (222). -/
theorem loss_bound222 (hb : 0≤B) (ap : 0≤α) {x : ℝ → X} {d g : ℝ} (dp : 0≤d)
    (gp : 0≤g) (op : ‖(D206 ν : Matrix J J ℝ)‖≤g)
    (h : ∀ r ∈ Icc (0:ℝ) B,layerSize (x r)≤d ∧ layerSize (deriv x r)≤d) :
    |loss222 ν ℓ B α x|≤|ℓ| * (2*(f₀*d*(j*(g*d))))*B := by
  have v (y : X) (q : layerSize y≤d) :
      |energy220 y (slots203 y (lossBoard220 ν))|≤f₀*d*(j*(g*d)) := by
    rw [←abs_neg,←energy_loss220 p]
    exact (energy_bound220 ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left q (by positivity))
      ((slots_size219 ..).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul op q (layer_size_nonneg _) gp) (by positivity)))
      (layer_size_nonneg _) (by positivity))
  have b := norm_setIntegral_le_of_norm_le_const (μ:=volume)
    (s:=Icc (0:ℝ) B) (f:=fun r => ℓ*Real.exp (-2*α*r)*(energy220 (x r) (slots203 (x r) (lossBoard220 ν))+
      energy220 (deriv x r) (slots203 (deriv x r) (lossBoard220 ν))))
    (C:=|ℓ| * (2*(f₀*d*(j*(g*d))))) (isCompact_Icc.measure_lt_top (μ:=volume))
  rw [Real.volume_real_Icc,sub_zero,max_eq_left hb] at b
  unfold loss222
  rw [←Real.norm_eq_abs]
  apply b
  intro r hr
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),two_mul]
  exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ap hr.1])))
    ((abs_add_le ..).trans (add_le_add (v _ (h r hr).1) (v _ (h r hr).2)))
    (abs_nonneg _) (abs_nonneg _)

end
end SlabHeat3D.EulerSum
