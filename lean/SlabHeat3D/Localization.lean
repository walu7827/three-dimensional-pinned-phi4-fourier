import SlabHeat3D.BathNoise
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Pathwise localization. For every prescribed horizon, the bounded smooth
cutoff equation has a solution for every continuous drive. Whenever that path
stays in the inner ball, its integral equation uses the original slab drift. -/
namespace SlabHeat3D
open Set Metric MeasureTheory
open scoped ContDiff NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]

private theorem boundedRecord {b : E → E} (hb : ContDiff ℝ 1 b)
    (hB : ∃ C : ℝ, ∀ y, ‖b y‖ ≤ C) {w : ℝ → E} (hw : Continuous w)
    (x₀ : E) {T : ℝ} (hT : 0 ≤ T) : ∃ X, IsRecord b w x₀ T X := by
  obtain ⟨C,hC⟩ := hB
  let L := C.toNNReal
  let r : ℝ≥0 := L * T.toNNReal
  let z := fun t => w t - w 0
  have hz : Continuous z := hw.sub continuous_const
  obtain ⟨R,hR⟩ := (isCompact_Icc (a:=0) (b:=T)).exists_bound_of_continuousOn hz.continuousOn
  let S := closedBall x₀ ((r:ℝ)+R)
  obtain ⟨K,hK⟩ := hb.contDiffOn.exists_lipschitzOnWith (s:=S) (by simp)
    (convex_closedBall ..) (isCompact_closedBall ..)
  have shifted {t : ℝ} (ht : t ∈ Icc 0 T) {y : E} (hy : y ∈ closedBall x₀ r) : y + z t ∈ S := by
    change dist (y + z t) x₀ ≤ (r:ℝ)+R
    rw [dist_eq_norm, show y + z t - x₀ = (y-x₀) + z t by abel]
    exact (norm_add_le ..).trans (add_le_add (by simpa [mem_closedBall, dist_eq_norm] using hy) (hR t ht))
  let F := fun (t : ℝ) (y : E) => b (y + z t)
  let t₀ : Icc (0:ℝ) T := ⟨0,le_rfl,hT⟩
  have hpic : IsPicardLindelof F t₀ x₀ r 0 L K := by
    constructor
    · intro t ht
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro x hx y hy
      simpa [F, dist_eq_norm] using hK.dist_le_mul _ (shifted ht hx) _ (shifted ht hy)
    · intro y _
      exact (hb.continuous.comp (continuous_const.add hz)).continuousOn
    · intro t _ y _
      exact (hC _).trans (Real.le_coe_toNNReal _)
    · change (L:ℝ) * max (T-0) (0-0) ≤ (r:ℝ)-0
      simp [r, hT]
  obtain ⟨y,hy₀,hy⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hcy : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  let X := fun t => y t + z t
  have hcX : ContinuousOn X (Icc 0 T) := hcy.add hz.continuousOn
  refine ⟨X,hcX,?_⟩
  intro t ht
  have subI : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hi : (∫ u in (0:ℝ)..t, b (X u)) = y t - y 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hcy.mono subI)
    · intro u hu
      exact (hy u (subI (mem_Icc_of_Ioo hu))).hasDerivAt (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2))
    · exact (hb.continuous.comp_continuousOn (hcX.mono subI)).intervalIntegrable_of_Icc ht.1
  change y t + z t = x₀ + _ + z t
  rw [hi, show y 0 = x₀ from hy₀]
  abel

variable {n M : ℕ} [NeZero M]

def cutSlabDrift (c : ContDiffBump (0 : Phase n M)) (ν g ε : ℝ) (x : Phase n M) :
    Phase n M := c x • slabDrift ν g ε x

theorem cutSlabDrift_smooth (c : ContDiffBump (0 : Phase n M)) (ν g ε : ℝ) :
    ContDiff ℝ ∞ (cutSlabDrift c ν g ε) := c.contDiff.smul (smooth_slabDrift ν g ε)

theorem cutoff_slab_record (c : ContDiffBump (0 : Phase n M)) (ν g ε d : ℝ)
    {l r : ℝ → Face M → ℝ} (hl : Continuous l) (hr : Continuous r) (x₀ : Phase n M)
    {T : ℝ} (hT : 0 ≤ T) : ∃ X, IsRecord (cutSlabDrift c ν g ε)
      (fun t => bathKick d (l t) (r t)) x₀ T X := by
  have hc := cutSlabDrift_smooth c ν g ε
  have hs : HasCompactSupport (cutSlabDrift c ν g ε) := c.hasCompactSupport.smul_right
  exact boundedRecord (hc.of_le (by simp)) (hc.continuous.bounded_above_of_compact_support hs)
    (bathKick_continuous d hl hr) x₀ hT

/-- The assertion concerns the whole prefix, so a later return into the ball
cannot turn an already exited trajectory back into an original solution. -/
theorem cutoff_original_on_prefix {c : ContDiffBump (0 : Phase n M)} {ν g ε : ℝ}
    {w X : ℝ → Phase n M} {x₀ : Phase n M} {T t : ℝ}
    (hX : IsRecord (cutSlabDrift c ν g ε) w x₀ T X) (ht : t ≤ T)
    (hstay : ∀ u ∈ Icc 0 t, X u ∈ closedBall 0 c.rIn) :
    IsRecord (slabDrift ν g ε) w x₀ t X := by
  refine ⟨hX.1.mono (Icc_subset_Icc_right ht),?_⟩
  intro v hv
  rw [hX.2 v ⟨hv.1,hv.2.trans ht⟩]
  congr 2
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hv.1] at hu
  simp [cutSlabDrift, c.one_of_mem_closedBall (hstay u ⟨hu.1,hu.2.trans hv.2⟩)]

/-- Nested cutoffs driven by the same path agree until the smaller one leaves
its inner ball. The larger solution needs no a priori bound on that prefix. -/
theorem cutoff_consistent {c₁ c₂ : ContDiffBump (0 : Phase n M)} {ν g ε : ℝ}
    {w X Y : ℝ → Phase n M} {x₀ : Phase n M} {T t : ℝ} (hw : Continuous w)
    (hX : IsRecord (cutSlabDrift c₁ ν g ε) w x₀ T X)
    (hY : IsRecord (cutSlabDrift c₂ ν g ε) w x₀ T Y) (ht : t ≤ T)
    (hr : c₁.rIn ≤ c₂.rIn) (hstay : ∀ u ∈ Icc 0 t, X u ∈ closedBall 0 c₁.rIn) :
    EqOn X Y (Icc 0 t) := by
  have hOrig := cutoff_original_on_prefix hX ht hstay
  have hX₂ : IsRecord (cutSlabDrift c₂ ν g ε) w x₀ t X := by
    refine ⟨hOrig.1,?_⟩
    intro v hv
    rw [hOrig.2 v hv]
    congr 2
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hv.1] at hu
    exact (show cutSlabDrift c₂ ν g ε (X u) = slabDrift ν g ε (X u) by
      simp [cutSlabDrift, c₂.one_of_mem_closedBall
        ((closedBall_subset_closedBall hr) (hstay u ⟨hu.1,hu.2.trans hv.2⟩))]).symm
  exact hX₂.eqOn ((cutSlabDrift_smooth c₂ ν g ε).of_le (by simp)) hw
    ⟨hY.1.mono (Icc_subset_Icc_right ht), fun v hv => hY.2 v ⟨hv.1,hv.2.trans ht⟩⟩

theorem prepared_sample_cutoff_record (c : ContDiffBump (0 : Phase n M)) (ν g ε d : ℝ)
    (z : Phase n M × BathSample M) {T : ℝ} (hT : 0 ≤ T) :
    ∃ X, IsRecord (cutSlabDrift c ν g ε)
      (fun t => bathKick d (faceRecord z.2 false t) (faceRecord z.2 true t)) z.1 T X :=
  cutoff_slab_record c ν g ε d (faceRecord_continuous z.2 false)
    (faceRecord_continuous z.2 true) z.1 hT

end
end SlabHeat3D
