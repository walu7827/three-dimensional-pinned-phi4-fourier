import SlabHeat3D.Limit222Clock
import SlabHeat3D.Limit222Summable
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
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "O" => complexObservable p zero_le_one a W
variable {B : ℝ}
local notation "F" => slabRead (n:=n) (M:=M) ν 1 ε B

local notation "G" => gibbs n M ν 1 ε
local notation "Y" => Lp ℂ 2 G
local notation "Z" => gradeMap213 (M:=M) p a s

variable {α ℓ : ℝ}

local notation "U" => ComplexSlots J (k+2)
local notation "m₀" => ((k+2:ℕ):ℝ)

/-- Apply the same clock constant to the periodic error and the damping.
Their two coefficients are kept separate until the final triangle bound. -/
theorem pair222 (hn : 0<n) (hb : 0≤B) (ap : 0≤α) (lp : 0≤ℓ)
    (sm : ε*Real.exp (fullGradeExponent ν 1*(((k+2:ℕ):ℝ)+1)^4)≤1/10)
    {x v : ℝ → U} (cv : Continuous v) (dx : ∀ r,HasDerivAt x (v r) r)
    {A : Matrix J J ℝ} {δ d t : ℝ} (dp : 0≤d) (tp : 0≤δ) (op : ‖A‖≤δ)
    {b : ℝ → Y} (cb : Continuous b)
    (h : ‖F (b+fun r => O (d • x r))-ℓ • F (fun r => O (slots203 (x r) A))‖≤t) :
    ‖F b‖≤t+gradeCost220 B*Real.exp (α*B)*((d+ℓ*δ*m₀)*norm222 B α x) := by
  have cx := continuous_iff_continuousAt.mpr (fun r => (dx r).continuousAt)
  have e : (fun r => O (d • x r))=d • (fun r => O (x r)) := by
    funext r
    simp only [Pi.smul_apply,←grade_eq213,map_smul]
  have c : Continuous (fun r => O (x r)) := by
    simp only [←grade_eq213]
    exact (Z).continuous.comp cx
  rw [e,slab_read_add p zero_le_one a hn hb (g₁:=d • (fun r => O (x r))) cb.continuousOn
    (c.const_smul d).continuousOn,slab_read_smul p zero_le_one a hn] at h
  have q := clock222 p a s hn hb ap sm cv dx (ContinuousLinearMap.id ℝ U)
    zero_le_one (fun y => (one_mul (layerSize y)).symm.le)
  rw [one_mul] at q
  have v₁ : ‖F (fun r => O (slots203 (x r) A))‖≤
      gradeCost220 B*Real.exp (α*B)*(m₀*δ*norm222 B α x) := by
    refine clock222 p a s hn hb ap sm cv dx (grade214 A (k+1)) (by positivity) ?_
    intro y
    rw [mul_assoc]
    exact (slots_size219 ..).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right op (layer_size_nonneg _)) (Nat.cast_nonneg _))
  have r := norm_add_le (F b+d • F (fun r => O (x r))-ℓ • F (fun r => O (slots203 (x r) A)))
    (ℓ • F (fun r => O (slots203 (x r) A))-d • F (fun r => O (x r)))
  rw [sub_add_sub_cancel,add_sub_cancel_right] at r
  refine r.trans ((add_le_add h ((norm_sub_le ..).trans ?_)).trans_eq (show t+
      (ℓ*(gradeCost220 B*Real.exp (α*B)*(m₀*δ*norm222 B α x))+
        d*(gradeCost220 B*Real.exp (α*B)*norm222 B α x))=_ by ring))
  rw [norm_smul,norm_smul,Real.norm_of_nonneg lp,Real.norm_of_nonneg dp]
  exact add_le_add (mul_le_mul_of_nonneg_left v₁ lp) (mul_le_mul_of_nonneg_left q dp)

end
end SlabHeat3D.EulerSum
