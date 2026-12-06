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
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "O" => complexObservable p zero_le_one a W
variable {B : ℝ}
local notation "F" => slabRead (n:=n) (M:=M) ν 1 ε B

local notation "Z" => gradeMap213 (M:=M) p a s
local notation "L" => generatorMap213 (M:=M) p a s

variable {α ℓ : ℝ}

local notation "U" => ComplexSlots J (k+2)

/-- (212) and the upper half of (173) give one constant for all fixed
grades. The small-coupling threshold still depends on the grade. -/
theorem clock222 (hn : 0<n) (hb : 0≤B) (ap : 0≤α)
    (sm : ε*Real.exp (fullGradeExponent ν 1*(((k+2:ℕ):ℝ)+1)^4)≤1/10)
    {x v : ℝ → U} (cv : Continuous v) (dx : ∀ r,HasDerivAt x (v r) r)
    (A : U →L[ℝ] U) {d : ℝ} (dp : 0≤d) (h : ∀ y,layerSize (A y)≤d*layerSize y) :
    ‖F (fun r => O (A (x r)))‖≤gradeCost220 B*Real.exp (α*B)*(d*norm222 B α x) := by
  have cx := continuous_iff_continuousAt.mpr (fun r => (dx r).continuousAt)
  have da (r) := A.hasFDerivAt.comp_hasDerivAt r (dx r)
  have e : deriv x=v := funext fun r => (dx r).deriv
  have f : deriv (A ∘ x)=A ∘ v := funext fun r => (da r).deriv
  have eq : (fun r => O (A (x r)))=Z ∘ (A ∘ x) := funext fun _ => (grade_eq213 ..).symm
  rw [eq]
  refine (grade_clock220 p a s hn hb sm (A.continuous.comp cv) da).trans ?_
  have q := compare222 (B:=B) cx (e.symm ▸ cv) (A.continuous.comp cx)
    (show Continuous (deriv (A ∘ x)) by rw [f]; exact A.continuous.comp cv) ap dp
    (fun r _ => by rw [e,f]; exact ⟨h _,h _⟩)
  exact (mul_le_mul_of_nonneg_left q (show 0≤gradeCost220 B from Real.sqrt_nonneg _)).trans_eq
    (by ring)

end
end SlabHeat3D.EulerSum
