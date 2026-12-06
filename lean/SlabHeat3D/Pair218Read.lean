import SlabHeat3D.Ret218Physical
import SlabHeat3D.Triple213Energy
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Y" => ComplexSlots J (k+3)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
open scoped ContDiff Interval
local notation "V" => slabVolume n M
local notation "Z" => gradeMap213 (k:=k+1) (M:=M) p a s
local notation "budget" => (ε*Real.exp (fullGradeExponent ν 1*(((k+3:ℕ):ℝ)+1)^4)≤1/10)

variable {B : ℝ}

/-- The actual R24 functional on a coefficient curve, with the Gibbs
grade and the original clock. The grade already symmetrizes its input. -/
def read218 (B : ℝ) (x : ℝ → Y) := slabRead ν 1 ε B (Z ∘ x)

theorem read_eq218 (B : ℝ) (x : ℝ → Y) :
    read218 p a s B x=slabRead ν 1 ε B (fun r =>
      complexObservable p zero_le_one a W (symSlots (x r))) := by
  unfold read218
  congr 1
  funext r
  change Z (x r)=_
  rw [←grade_eq213]
  exact Lp.ext ((grade_ae213 p a s _).trans
    ((grade_sym199 p a s (x r)).symm ▸ (grade_ae213 p a s (symSlots (x r))).symm))

def readCost218 (B : ℝ) (k : ℕ) :=
  Real.sqrt ((2+2*B^2)*B*(2*((k+3).factorial:ℝ)))

private theorem energy218 (hb : 0≤B) (small : budget) {x : ℝ → Y} {D : ℝ}
    (h : ∀ r ∈ Icc (0:ℝ) B,layerSize (x r)≤D) :
    (∫ r in (0:ℝ)..B,‖Z (x r)‖^2/V)≤B*((2*((k+3).factorial:ℝ))*D^2) := by
  rw [intervalIntegral.integral_of_le hb]
  have vp : 0<(V:ℝ) := slab_volume_pos
  have eq : (∫ _ in Ioc (0:ℝ) B,(2*((k+3).factorial:ℝ))*D^2)=
      B*((2*((k+3).factorial:ℝ))*D^2) := by
    rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hb,smul_eq_mul]
  rw [←eq]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) (integrable_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have q := (grade_size213 p a s (k:=k+1) (b:=k+3) le_rfl small (x r)).trans
    (mul_le_mul_of_nonneg_left (h r ⟨hr.1.le,hr.2⟩) (Real.sqrt_nonneg _))
  simpa only [div_pow,Real.sq_sqrt vp.le,mul_pow,Real.sq_sqrt (by positivity :
    0≤2*((k+3).factorial:ℝ))] using pow_le_pow_left₀ (by positivity) q 2

theorem read_bound218 (hn : 0<n) (hb : 0≤B) (small : budget) {x v : ℝ → Y} {D : ℝ}
    (dp : 0≤D) (cv : Continuous v) (dx : ∀ r,HasDerivAt x (v r) r)
    (q : ∀ r ∈ Icc (0:ℝ) B,layerSize (x r)≤D ∧ layerSize (v r)≤D) :
    ‖read218 p a s B x‖≤readCost218 B k*D := by
  have h := smooth_clock_test p zero_le_one a hn hb ((Z).continuous.comp cv).continuousOn
    (fun r _ => (Z).hasFDerivAt.comp_hasDerivAt r (dx r))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) dp)).mp
  refine h.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (energy218 p a s hb small (x:=x) (fun r hr => (q r hr).1)) (by norm_num))
    (mul_le_mul_of_nonneg_left (energy218 p a s hb small (x:=v) (fun r hr => (q r hr).2))
      (by positivity))).trans_eq ?_)
  simp only [mul_pow,Real.sq_sqrt (by positivity : 0≤(2+2*B^2)*B*(2*((k+3).factorial:ℝ)))]
  ring

theorem read_add218 (hn : 0<n) (hb : 0≤B) {x y : ℝ → Y} (cx : Continuous x) (cy : Continuous y) :
    read218 p a s B (fun r => x r+y r)=read218 p a s B x+read218 p a s B y := by
  rw [read218,read218,read218,←slab_read_add p zero_le_one a hn hb
    ((Z).continuous.comp cx).continuousOn ((Z).continuous.comp cy).continuousOn]
  exact congrArg _ (funext fun r => (Z).map_add (x r) (y r))

theorem read_smul218 (hn : 0<n) (B c : ℝ) (x : ℝ → Y) :
    read218 p a s B (fun r => c • x r)=c • read218 p a s B x := by
  rw [read218,read218,←slab_read_smul p zero_le_one a hn]
  exact congrArg _ (funext fun r => (Z).map_smul c (x r))

end
end SlabHeat3D.EulerSum
