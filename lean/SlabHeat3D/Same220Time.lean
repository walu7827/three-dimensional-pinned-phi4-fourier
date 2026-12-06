import SlabHeat3D.Same220Interior
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "X" => ComplexSlots J (k+3)
variable {ν ε ℓ B : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "C" => (energyDriftMatrix W)ᵀ
local notation "Z" => (Z206 (n:=n) (M:=M) ν)
local notation "L" => ((k+3:ℕ):ℝ)
local notation "F" => read218 (k:=k) (M:=M) p a s B
local notation "H" => grade214 C (k+2)
local notation "A" => grade214 Z (k+2)
local notation "sm" => (ε*Real.exp (fullGradeExponent ν 1*(((k+5:ℕ):ℝ)+1)^4)≤1/10)
open Fin.CommRing

theorem time_same220 {x v : ℝ → X} (hb : 0≤B) (cv : Continuous v)
    (dx : ∀ r,HasDerivAt x (v r) r) : Time213 B x v := by
  have cx := continuous_iff_continuousAt.mpr (fun r => (dx r).continuousAt)
  refine ⟨cx.continuousOn,segment_l2 hb cv.continuousOn,?_⟩
  intro u w _ _ _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => dx r) (cv.intervalIntegrable u w)

theorem energy_same220 {D : ℝ} {x : ℝ → X} (hb : 0≤B)
    (b : ∀ r ∈ Icc (0:ℝ) B,layerSize (x r)≤D) :
    (∫ r in (0:ℝ)..B,layerSize (x r)^2)≤B*D^2 := by
  rw [intervalIntegral.integral_of_le hb]
  have eq : (∫ _ in Ioc (0:ℝ) B,D^2)=B*D^2 := by
    rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hb,smul_eq_mul]
  rw [←eq]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact pow_le_pow_left₀ (layer_size_nonneg _) (b r ⟨hr.1.le,hr.2⟩) 2

theorem weak_clock220 (hn : 0<n) (hb : 0<B) (small : sm)
    {x v : ℝ → X} (cv : Continuous v) (dx : ∀ r,HasDerivAt x (v r) r)
    {D : ℝ} (b : ∀ r ∈ Icc (0:ℝ) B,layerSize (A (x r))≤D ∧ layerSize (A (v r))≤D) :
    ‖F (((H).comp A) ∘ x)‖≤rate213 ν B (k+1) (B*D^2) ε n := by
  have t := time_same220 hb.le ((A).continuous.comp cv)
    (x:=A ∘ x) (fun r => (A).hasFDerivAt.comp_hasDerivAt r (dx r))
  have q := bound213 p a s hn hb small t
    (energy_same220 hb.le (x:=A ∘ x) (fun r hr => (b r hr).1))
    (energy_same220 hb.le (x:=A ∘ v) (fun r hr => (b r hr).2))
  simp only [read218,Function.comp_def,ContinuousLinearMap.comp_apply,harmonic_grade219,grade_eq213]
  exact q

/-- Real linearity in the fixed operator acting on the curve. -/
def clock_map220 (hn : 0<n) (hb : 0≤B) {x : ℝ → X} (cx : Continuous x) :
    (X →L[ℝ] X) →ₗ[ℝ] ℂ where
  toFun D := F (D ∘ x)
  map_add' D E := read_add218 p a s hn hb (D.continuous.comp cx) (E.continuous.comp cx)
  map_smul' c D := read_smul218 p a s hn B c (D ∘ x)

end
end SlabHeat3D.EulerSum
