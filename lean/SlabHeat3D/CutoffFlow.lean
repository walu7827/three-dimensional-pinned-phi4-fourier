import SlabHeat3D.Localization
import Mathlib.Topology.ContinuousMap.Compact

/-! Dependence on the initial state and the continuous driving path, on a
prescribed finite interval. The metric for the driving paths is the sup metric. -/
namespace SlabHeat3D
open Set Metric MeasureTheory
open scoped ContDiff NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Comparing additive records only requires a drift bound between their two
current states, at each time. This also applies before any spatial truncation. -/
theorem record_stability_on_paths {b : E → E} {K : ℝ≥0} (hK : 0 < (K:ℝ))
    (hb : Continuous b) {w v X Y : ℝ → E} (hw : Continuous w) (hv : Continuous v)
    {x y : E} {T D : ℝ} (hX : IsRecord b w x T X) (hY : IsRecord b v y T Y)
    (hd : ∀ u ∈ Icc 0 T, ‖(w u - w 0) - (v u - v 0)‖ ≤ D)
    (hpair : ∀ u ∈ Icc 0 T, dist (b (X u)) (b (Y u)) ≤ (K:ℝ)*dist (X u) (Y u))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (X t) (Y t) ≤ (dist x y + D) * Real.exp ((K:ℝ)*t) := by
  let Z := fun u => (w u - w 0) - (v u - v 0)
  let U := fun u => (X u - (w u - w 0)) - (Y u - (v u - v 0))
  have dec (u) : X u - Y u = U u + Z u := by dsimp [U,Z]; abel
  have normXY (u) (hu : u ∈ Icc 0 T) : ‖X u - Y u‖ ≤ ‖U u‖ + D := by
    rw [dec]
    exact (norm_add_le ..).trans (add_le_add le_rfl (hd u hu))
  have huc : ContinuousOn U (Icc 0 T) :=
    (hX.1.sub (hw.sub continuous_const).continuousOn).sub (hY.1.sub (hv.sub continuous_const).continuousOn)
  have hu' (u) (hu : u ∈ Ico 0 T) :
      HasDerivWithinAt U (b (X u) - b (Y u)) (Ici u) u :=
    (hX.deriv_sub_drive hb hu).sub (hY.deriv_sub_drive hb hu)
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  have hu0 : ‖U 0‖ ≤ dist x y := by simp [U,hX.2 0 h0,hY.2 0 h0,dist_eq_norm]
  have bd (u) (hu : u ∈ Ico 0 T) : ‖b (X u)-b (Y u)‖ ≤ (K:ℝ)*‖U u‖ + (K:ℝ)*D := by
    have h := hpair u ⟨hu.1,hu.2.le⟩
    simp only [dist_eq_norm] at h
    rw [← mul_add]
    exact h.trans (mul_le_mul_of_nonneg_left (normXY u ⟨hu.1,hu.2.le⟩) K.coe_nonneg)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le huc hu' hu0 bd t ht
  rw [gronwallBound_of_K_ne_0 hK.ne', sub_zero, mul_div_cancel_left₀ D hK.ne'] at h
  rw [dist_eq_norm (X t)]
  linarith [normXY t ht]

variable {n M : ℕ} [NeZero M]

theorem cutoff_lipschitz (c : ContDiffBump (0 : Phase n M)) (ν g ε : ℝ) :
    ∃ K : ℝ≥0, 0 < (K:ℝ) ∧ LipschitzWith K (cutSlabDrift c ν g ε) := by
  have hs : HasCompactSupport (cutSlabDrift c ν g ε) := c.hasCompactSupport.smul_right
  have hc := cutSlabDrift_smooth c ν g ε
  obtain ⟨B,hB⟩ := (hc.fderiv_right (by simp : (∞:WithTop ℕ∞) + 1 ≤ ∞)).continuous.bounded_above_of_compact_support (hs.fderiv (𝕜:=ℝ))
  refine ⟨B.toNNReal+1,by positivity,lipschitzWith_of_nnnorm_fderiv_le (hc.differentiable (by simp)) ?_⟩
  intro x
  change ‖fderiv ℝ (cutSlabDrift c ν g ε) x‖ ≤ (B.toNNReal:ℝ)+1
  linarith [hB x, Real.le_coe_toNNReal B]

abbrev DriveData (n M : ℕ) (T : ℝ) := Phase n M × C(Icc (0:ℝ) T, Phase n M)

variable (c : ContDiffBump (0 : Phase n M)) (ν g ε : ℝ) {T : ℝ} (hT : 0 ≤ T)

private def extDrive (u : DriveData n M T) (v : ℝ) := u.2 (projIcc 0 T hT v)

private theorem hasFlow (u : DriveData n M T) :
    ∃ X, IsRecord (cutSlabDrift c ν g ε) (extDrive hT u) u.1 T X := by
  have hc := cutSlabDrift_smooth c ν g ε
  have hs : HasCompactSupport (cutSlabDrift c ν g ε) := c.hasCompactSupport.smul_right
  exact boundedRecord (hc.of_le (by simp)) (hc.continuous.bounded_above_of_compact_support hs)
    (u.2.continuous.comp continuous_projIcc) u.1 hT

def cutoffFlow (u : DriveData n M T) : C(Icc (0:ℝ) T, Phase n M) :=
  ⟨_, continuousOn_iff_continuous_restrict.mp (hasFlow c ν g ε hT u).choose_spec.1⟩

theorem cutoffFlow_spec (u : DriveData n M T) :
    IsRecord (cutSlabDrift c ν g ε) (fun t => u.2 (projIcc 0 T hT t)) u.1 T
      (fun t => cutoffFlow c ν g ε hT u (projIcc 0 T hT t)) := by
  have hx := (hasFlow c ν g ε hT u).choose_spec
  refine ⟨((cutoffFlow c ν g ε hT u).continuous.comp continuous_projIcc).continuousOn, ?_⟩
  intro t ht
  simp only [projIcc_of_mem _ ht]
  change (hasFlow c ν g ε hT u).choose t = _
  rw [hx.2 t ht]
  congr 2
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp only [projIcc_of_mem _ (show s ∈ Icc (0:ℝ) T from ⟨hs.1,hs.2.trans ht.2⟩)]
    rfl
  · simp [extDrive,projIcc_of_mem _ ht]

theorem cutoffFlow_lipschitz : ∃ L : ℝ≥0, LipschitzWith L (cutoffFlow c ν g ε hT) := by
  obtain ⟨K,hK,hb⟩ := cutoff_lipschitz c ν g ε
  let L := (3 * Real.exp ((K:ℝ)*T)).toNNReal
  have hL : (L:ℝ) = 3 * Real.exp ((K:ℝ)*T) := Real.coe_toNNReal _ (by positivity)
  refine ⟨L,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  apply (ContinuousMap.dist_le (mul_nonneg L.coe_nonneg dist_nonneg)).mpr
  intro u
  let D := dist x.2 y.2
  have hd (v : ℝ) : ‖extDrive hT x v - extDrive hT y v‖ ≤ D := by
    simpa only [extDrive,← dist_eq_norm] using
      (ContinuousMap.dist_apply_le_dist (f:=x.2) (g:=y.2) (projIcc 0 T hT v))
  have hs (v : ℝ) (_hv : v ∈ Icc 0 T) :
      ‖(extDrive hT x v - extDrive hT x 0) - (extDrive hT y v - extDrive hT y 0)‖ ≤ 2*D := by
    rw [show (extDrive hT x v - extDrive hT x 0) - (extDrive hT y v - extDrive hT y 0) =
      (extDrive hT x v - extDrive hT y v) - (extDrive hT x 0 - extDrive hT y 0) by abel]
    exact (norm_sub_le ..).trans (by linarith [hd 0,hd v])
  have h := record_stability_on_paths hK hb.continuous (x.2.continuous.comp continuous_projIcc)
    (y.2.continuous.comp continuous_projIcc) (hasFlow c ν g ε hT x).choose_spec
    (hasFlow c ν g ε hT y).choose_spec hs (fun _ _ => hb.dist_le_mul _ _) u.property
  have h1 : dist x.1 y.1 ≤ dist x y := le_max_left _ _
  have h2 : D ≤ dist x y := le_max_right _ _
  have he : Real.exp ((K:ℝ)*(u:ℝ)) ≤ Real.exp ((K:ℝ)*T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left u.2.2 hK.le)
  rw [hL]
  refine h.trans ?_
  calc
    _ ≤ (3 * dist x y) * Real.exp ((K:ℝ)*T) :=
      mul_le_mul (by linarith) he (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

end
end SlabHeat3D
