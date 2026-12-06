import SlabHeat3D.Transfer223Point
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
local notation "Mat" => Matrix I I ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "Y" => ComplexSlots J (k+3)
local notation "F" => (Nat.factorial (k+1):ℝ)
variable {B ν ε ℓ : ℝ}

variable {α : ℝ}

theorem continuous_energy223 {x y : ℝ → X} (cx : Continuous x) (cy : Continuous y) :
    Continuous (fun r => energy220 (x r) (y r)) := by
  change Continuous (fun r => F*inner ℝ (pack204 (x r)) (pack204 (y r)))
  exact continuous_const.mul ((pack204.continuous.comp cx).inner (pack204.continuous.comp cy))

/-- The two source terms on layer i+1 when taking the weighted real
energy identities of (214) and its derivative. -/
def transfer223 (U : Mat) (ε B α : ℝ) (x : ℝ → X) (y : ℝ → Y) :=
  ∫ r in Icc (0:ℝ) B,Real.exp (-2*α*r)*
    ((n:ℝ)*ε*energy220 (y r) (complexRaise U⁻¹ (x r))+
     (n:ℝ)*ε*energy220 (deriv y r) (complexRaise U⁻¹ (deriv x r)))

theorem integral223 (U : Mat) (hb : 0≤B) (ap : 0≤α)
    {x : ℝ → X} {y : ℝ → Y}
    (cx : Continuous x) (dx : Continuous (deriv x))
    (cy : Continuous y) (dy : Continuous (deriv y)) {t : ℝ}
    (h : ∀ r ∈ Icc (0:ℝ) B,row223 U ε ν ℓ B t (x r) (y r) ∧
      row223 U ε ν ℓ B t (deriv x r) (deriv y r)) :
    |transfer223 U ε B α x y-loss222 ν ℓ B α x|≤(t+t)*B := by
  have w : Continuous (fun r : ℝ => Real.exp (-2*α*r)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id')
  have v : Continuous (complexRaise U⁻¹ : X → Y) := complex_raise_continuous _
  have L : Continuous (fun z : X => slots203 z (lossBoard220 ν)) :=
    (grade214 (lossBoard220 ν) k).continuous
  have f : Continuous (fun r => Real.exp (-2*α*r)*
      ((n:ℝ)*ε*energy220 (y r) (complexRaise U⁻¹ (x r))+
       (n:ℝ)*ε*energy220 (deriv y r) (complexRaise U⁻¹ (deriv x r)))) :=
    w.mul ((continuous_const.mul (continuous_energy223 cy (v.comp cx))).add
      (continuous_const.mul (continuous_energy223 dy (v.comp dx))))
  have g : Continuous (fun r => ℓ*Real.exp (-2*α*r)*
      (energy220 (x r) (slots203 (x r) (lossBoard220 ν))+
       energy220 (deriv x r) (slots203 (deriv x r) (lossBoard220 ν)))) :=
    (continuous_const.mul w).mul ((continuous_energy223 cx (L.comp cx)).add
      (continuous_energy223 dx (L.comp dx)))
  unfold transfer223 loss222
  rw [←integral_sub (f.integrableOn_Icc) (g.integrableOn_Icc),←Real.norm_eq_abs]
  have len : volume.real (Icc (0:ℝ) B)=B := by
    rw [Real.volume_real_Icc,sub_zero,max_eq_left hb]
  refine (norm_setIntegral_le_of_norm_le_const (C:=t+t)
    (isCompact_Icc.measure_lt_top (μ:=volume)) ?_).trans_eq (congrArg ((t+t)*·) len)
  intro r hr
  have e : Real.exp (-2*α*r)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ap hr.1])
  have b {u v c d : ℝ} (q : |u-ℓ*c|≤t) (s : |v-ℓ*d|≤t) :
      |Real.exp (-2*α*r)*(u+v)-ℓ*Real.exp (-2*α*r)*(c+d)|≤t+t := by
    rw [show Real.exp (-2*α*r)*(u+v)-ℓ*Real.exp (-2*α*r)*(c+d)=
      Real.exp (-2*α*r)*((u-ℓ*c)+(v-ℓ*d)) by ring,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) e).trans
      ((abs_add_le ..).trans (add_le_add q s))
  rw [Real.norm_eq_abs]
  exact b (h r hr).1.2.2 (h r hr).2.2.2

end
end SlabHeat3D.EulerSum
