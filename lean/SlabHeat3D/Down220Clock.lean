import SlabHeat3D.Down220Frame
import SlabHeat3D.Down220Board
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
local notation "X" => ComplexSlots J (k+2)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "G" => gibbs n M ν 1 ε
local notation "H" => Lp ℂ 2 G
local notation "V" => slabVolume n M
local notation "Z" => gradeMap213 (k:=k) (M:=M) p a s
local notation "budget" => (ε*Real.exp (fullGradeExponent ν 1*(((k+2:ℕ):ℝ)+1)^4)≤1/10)
open scoped ContDiff Interval

variable {B : ℝ}

include p a in
private theorem clock_major220 (hn : 0<n) (hb : 0≤B) {x v : ℝ → H}
    (cv : Continuous v) (dx : ∀ r,HasDerivAt x (v r) r) {g : ℝ → ℝ}
    (cg : Continuous g) (b : ∀ r ∈ Icc (0:ℝ) B,‖x r‖^2/V≤g r ∧ ‖v r‖^2/V≤g r) :
    ‖slabRead ν 1 ε B x‖^2≤(2+2*B^2)*(∫ r in Icc (0:ℝ) B,g r) := by
  have vp : 0<(V:ℝ) := slab_volume_pos
  have h := smooth_clock_test p zero_le_one a hn hb cv.continuousOn (fun r _ => dx r)
  simp only [intervalIntegral.integral_of_le hb] at h
  have q (y : ℝ → H) (hy : ∀ r ∈ Icc (0:ℝ) B,‖y r‖^2/V≤g r) :
      (∫ r in Ioc (0:ℝ) B,‖y r‖^2/V)≤∫ r in Icc (0:ℝ) B,g r := by
    rw [←integral_Icc_eq_integral_Ioc]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
      (cg.continuousOn.integrableOn_compact isCompact_Icc) ?_
    exact (ae_restrict_mem measurableSet_Icc).mono hy
  rw [slabRead,intervalIntegral.integral_of_le hb,add_mul]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (q x (fun r hr => (b r hr).1)) (by norm_num))
    (mul_le_mul_of_nonneg_left (q v (fun r hr => (b r hr).2)) (by positivity)))

def clockCost220 (B : ℝ) := Real.sqrt ((2+2*B^2)*B)

include p a in
theorem clock_bound220 (hn : 0<n) (hb : 0≤B) {x v : ℝ → H}
    (cv : Continuous v) (dx : ∀ r,HasDerivAt x (v r) r) {D : ℝ} (dp : 0≤D)
    (b : ∀ r ∈ Icc (0:ℝ) B,‖x r‖/Real.sqrt V≤D ∧ ‖v r‖/Real.sqrt V≤D) :
    ‖slabRead ν 1 ε B x‖≤clockCost220 B*D := by
  have vp : 0<(V:ℝ) := slab_volume_pos
  have q (y : H) (h : ‖y‖/Real.sqrt V≤D) : ‖y‖^2/V≤D^2 := by
    simpa only [div_pow,Real.sq_sqrt vp.le] using pow_le_pow_left₀ (by positivity) h 2
  have h := clock_major220 p a hn hb cv dx (continuous_const (y:=D^2))
    (fun r hr => ⟨q _ (b r hr).1,q _ (b r hr).2⟩)
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hb,smul_eq_mul] at h
  unfold clockCost220
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_assoc]
  exact h

def gradeCost220 (B : ℝ) := Real.sqrt ((2+2*B^2)*2)

/-- Use (212) with the factorial time norm of (218). This includes
output degree two when l=0 and uses the same volume as the clock. -/
theorem grade_clock220 (hn : 0<n) (hb : 0≤B) (small : budget)
    {x v : ℝ → X} (cv : Continuous v) (dx : ∀ r,HasDerivAt x (v r) r) :
    ‖slabRead ν 1 ε B (Z ∘ x)‖≤gradeCost220 B*gradeH1218 B x := by
  have vp : 0<(V:ℝ) := slab_volume_pos
  have cx := continuous_iff_continuousAt.mpr (fun r => (dx r).continuousAt)
  let F := ((k+2).factorial:ℝ)
  have fp : 0≤F := by unfold F; positivity
  have q (y : X) : ‖Z y‖^2/V≤2*F*layerSize y^2 := by
    have j := pow_le_pow_left₀ (by positivity) (grade_size213 p a s (k:=k) le_rfl small y) 2
    simpa only [div_pow,Real.sq_sqrt vp.le,mul_pow,Real.sq_sqrt
      (by positivity : 0≤2*((k+2).factorial:ℝ))] using j
  have c {y : ℝ → X} (hy : Continuous y) : Continuous (fun r => layerSize (y r)) := by
    simp only [←pack_norm204]
    exact (pack204.continuous.comp hy).norm
  let g := fun r => layerSize (x r)^2+layerSize (v r)^2
  have cg : Continuous g := ((c cx).pow 2).add ((c cv).pow 2)
  have h := clock_major220 p a hn hb ((Z).continuous.comp cv)
    (fun r => (Z).hasFDerivAt.comp_hasDerivAt r (dx r)) (cg.const_mul (2*F))
    (fun r _ => ⟨(q _).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)),
      (q _).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))⟩)
  rw [integral_const_mul] at h
  have eq : deriv x=v := funext fun r => (dx r).deriv
  have gp : 0≤∫ r in Icc (0:ℝ) B,g r := integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold gradeCost220 gradeH1218
  rw [eq]
  change _≤Real.sqrt _*Real.sqrt (F*(∫ r in Icc (0:ℝ) B,g r))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (mul_nonneg fp gp)]
  exact h.trans_eq (by ring)

end
end SlabHeat3D.EulerSum
