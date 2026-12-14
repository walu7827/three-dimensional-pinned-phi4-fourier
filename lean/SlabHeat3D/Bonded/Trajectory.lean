import SlabHeat3D.Trajectory
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.Preparation
import SlabHeat3D.Bonded.Slab
/-! Local trajectories of the original finite slab with continuous additive forcing
on both faces. We subtract the noise before applying Picard–Lindelöf. No time
derivative of either noise record occurs. -/
namespace SlabHeat3D.Bonded
open Set Metric MeasureTheory
open scoped ContDiff NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]

def slabDrift (ν g ε : ℝ) (x : Phase n M) : Phase n M :=
  (x.2, fun s => -positionD s (energy ν g ε) x - friction s * x.2 s)

private theorem localRecord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {b : E → E} (hb : ContDiff ℝ 1 b) {w : ℝ → E} (hw : Continuous w) (x₀ : E) :
    ∃ T > 0, ∃ X, IsRecord b w x₀ T X := by
  let z := fun t => w t - w 0
  have hz : Continuous z := hw.sub continuous_const
  obtain ⟨R,hR⟩ := (isCompact_Icc (a:=0) (b:=1)).exists_bound_of_continuousOn hz.continuousOn
  let S := closedBall x₀ (1+R)
  obtain ⟨K,hK⟩ := hb.contDiffOn.exists_lipschitzOnWith (s:=S) (by simp)
    (convex_closedBall ..) (isCompact_closedBall ..)
  obtain ⟨C,hC⟩ := (isCompact_closedBall x₀ (1+R)).exists_bound_of_continuousOn hb.continuous.continuousOn
  let L := C.toNNReal
  let T := min 1 (1/((L:ℝ)+1))
  have hT : 0 < T := lt_min zero_lt_one (by positivity)
  have shifted {t : ℝ} (ht : t ∈ Icc 0 T) {y : E} (hy : y ∈ closedBall x₀ 1) : y + z t ∈ S := by
    change dist (y + z t) x₀ ≤ 1+R
    rw [dist_eq_norm, show y + z t - x₀ = (y-x₀) + z t by abel]
    exact (norm_add_le ..).trans (add_le_add (by simpa [mem_closedBall, dist_eq_norm] using hy)
      (hR t ⟨ht.1,ht.2.trans (min_le_left ..)⟩))
  let F := fun (t : ℝ) (y : E) => b (y + z t)
  let t₀ : Icc (0:ℝ) T := ⟨0, le_rfl, hT.le⟩
  have hpic : IsPicardLindelof F t₀ x₀ 1 0 L K := by
    constructor
    · intro t ht
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro x hx y hy
      simpa [F, dist_eq_norm] using hK.dist_le_mul _ (shifted ht hx) _ (shifted ht hy)
    · intro y _
      exact (hb.continuous.comp (continuous_const.add hz)).continuousOn
    · intro t ht y hy
      exact (hC _ (shifted ht hy)).trans (Real.le_coe_toNNReal _)
    · change (L:ℝ) * max (T-0) (0-0) ≤ (1:ℝ)-0
      simp only [sub_zero, sub_self, max_eq_left hT.le]
      have h := (le_div_iff₀ (by positivity : 0 < (L:ℝ)+1)).mp (min_le_right 1 (1/((L:ℝ)+1)))
      nlinarith [mul_comm (L:ℝ) T]
  obtain ⟨y,hy₀,hy⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hcy : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  let X := fun t => y t + z t
  have hcX : ContinuousOn X (Icc 0 T) := hcy.add hz.continuousOn
  refine ⟨T,hT,X,hcX,?_⟩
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

section Uniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {b : E → E} {w : ℝ → E} {x₀ : E} {T : ℝ} {X Y : ℝ → E}

end Uniqueness

end
end SlabHeat3D.Bonded
