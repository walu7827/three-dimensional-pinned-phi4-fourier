import SlabHeat3D.Seed217Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "X" => ComplexSlots J (k+1)
variable {B : ℝ}

/-- R24 §5. Both terms use the output degree factorial and the original
volume normalization in layerSize. Used on continuously differentiable curves. -/
def gradeH1218 (B : ℝ) (x : ℝ → ComplexSlots J k) :=
  Real.sqrt ((k.factorial:ℝ)*(∫ t in Icc (0:ℝ) B,layerSize (x t)^2+layerSize (deriv x t)^2))

def timeFactor218 (B : ℝ) (j : ℕ) := Real.sqrt ((j.factorial:ℝ)*B*2)

theorem grade_bound218 (hb : 0≤B) {x : ℝ → X} (cx : Continuous x) (cd : Continuous (deriv x))
    {D : ℝ} (dp : 0≤D) (q : ∀ t ∈ Icc (0:ℝ) B,layerSize (x t)≤D ∧ layerSize (deriv x t)≤D) :
    gradeH1218 B x≤timeFactor218 B (k+1)*D := by
  have c {y : ℝ → X} (h : Continuous y) : Continuous (fun t => layerSize (y t)) := by
    simp only [←pack_norm204]
    exact (pack204.continuous.comp h).norm
  have i := (((c cx).pow 2).add ((c cd).pow 2)).continuousOn.integrableOn_compact
    (K:=Icc (0:ℝ) B) (μ:=volume) isCompact_Icc
  have u : (∫ t in Icc (0:ℝ) B,layerSize (x t)^2+layerSize (deriv x t)^2)≤B*(2*D^2) := by
    have h : (∫ _ in Icc (0:ℝ) B,2*D^2)=B*(2*D^2) := by
      rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hb,smul_eq_mul]
    rw [←h]
    apply setIntegral_mono_on i (integrable_const _) measurableSet_Icc
    intro t ht
    rw [two_mul]
    exact add_le_add (pow_le_pow_left₀ (layer_size_nonneg _) (q t ht).1 2)
      (pow_le_pow_left₀ (layer_size_nonneg _) (q t ht).2 2)
  unfold gradeH1218 timeFactor218
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _))).trans_eq ?_
  rw [←mul_assoc,←mul_assoc,Real.sqrt_mul (by positivity),Real.sqrt_sq dp]

variable (U : Matrix (Site n M) (Site n M) ℝ) (ε : ℝ) (P Q : RealPoly211) (K : ℕ) (H : SlotLevel n M l 0)
local notation "Z" => state214 (n:=n) (M:=M) (l:=l) U ε P Q K H

theorem state_deriv218 {w : ℝ → ℂ} (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B)
    (i : ℕ) (r : ℝ) : HasDerivAt (Z w i) (Z (deriv w) i r) r := by
  have e := state_time214 U ε P Q K H cw sw i 1
  rw [iteratedDeriv_one,iteratedDeriv_one] at e
  rw [←e]
  cases i with
  | zero => exact (input214 U ε P Q K H cw.continuous r).differentiableAt.hasDerivAt
  | succ i => exact (rise214 U ε P Q K H cw.continuous i r).differentiableAt.hasDerivAt

/-- Move the actual time derivative through a coefficient operator. -/
theorem map_deriv218 {w : ℝ → ℂ} (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B)
    (i : ℕ) (L : SlotLevel n M l i →L[ℝ] X) :
    deriv (fun r : ℝ => L (Z w i r))=fun r => L (Z (deriv w) i r) := by
  funext r
  exact (L.hasFDerivAt.comp_hasDerivAt r (state_deriv218 U ε P Q K H cw sw i r)).deriv

theorem map_bound218 {w : ℝ → ℂ} (hb : 0≤B) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B)
    (i : ℕ) (L : SlotLevel n M l i →L[ℝ] X) {D : ℝ} (dp : 0≤D)
    (q : ∀ r ∈ Icc (0:ℝ) B,layerSize (L (Z w i r))≤D ∧ layerSize (L (Z (deriv w) i r))≤D) :
    gradeH1218 B (fun r => L (Z w i r))≤timeFactor218 B (k+1)*D := by
  apply grade_bound218 (x:=fun r => L (Z w i r)) hb (L.continuous.comp (state_cont214 U ε P Q K H cw.continuous i)) _ dp
  · rw [map_deriv218 U ε P Q K H cw sw]
    exact q
  · rw [map_deriv218 U ε P Q K H cw sw]
    exact L.continuous.comp (state_cont214 U ε P Q K H (cw.continuous_deriv (by simp)) i)

end
end SlabHeat3D.EulerSum
