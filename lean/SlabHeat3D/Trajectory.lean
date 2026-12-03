import SlabHeat3D.Energy
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall

/-! Local trajectories of the original finite slab with continuous additive forcing
on both faces. We subtract the noise before applying Picard–Lindelöf. No time
derivative of either noise record occurs. -/
namespace SlabHeat3D
open Set Metric MeasureTheory
open scoped ContDiff NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

def friction (s : Site n M) : ℝ :=
  (if s.1 = 0 then 1 else 0) + (if s.1 = Fin.last n then 1 else 0)

def slabDrift (ν g ε : ℝ) (x : Phase n M) : Phase n M :=
  (x.2, fun s => -positionD s (energy ν g ε) x - friction s * x.2 s)

theorem smooth_slabDrift (ν g ε : ℝ) : ContDiff ℝ ∞ (slabDrift (n:=n) (M:=M) ν g ε) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ (energy (n:=n) (M:=M) ν g ε)) :=
    (smooth_energy ν g ε).fderiv_right (by simp)
  apply contDiff_snd.prodMk
  apply contDiff_pi.mpr
  intro s
  exact ((hd.clm_apply (contDiff_const (c := (Pi.single s 1,0)))).neg).sub
    (contDiff_const.mul ((contDiff_apply ℝ ℝ s).comp contDiff_snd))

/-- Face Brownian coordinates enter the momentum equations with amplitude √(2T).
The theorem below applies to each continuous choice of the two input records. -/
def bathKick (d : ℝ) (l r : Face M → ℝ) : Phase n M :=
  (0, fun s => (if s.1 = 0 then Real.sqrt (2*(1+d/2)) * l s.2 else 0) +
    (if s.1 = Fin.last n then Real.sqrt (2*(1-d/2)) * r s.2 else 0))

omit [NeZero M] in
theorem bathKick_continuous (d : ℝ) {l r : ℝ → Face M → ℝ}
    (hl : Continuous l) (hr : Continuous r) :
    Continuous (fun t => bathKick (n:=n) d (l t) (r t)) := by
  apply continuous_const.prodMk
  apply continuous_pi
  intro s
  dsimp only
  split_ifs <;> fun_prop

/-- A continuous trajectory solving the additive integral equation on [0,T]. -/
def IsRecord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : E → E)
    (w : ℝ → E) (x₀ : E) (T : ℝ) (X : ℝ → E) : Prop :=
  ContinuousOn X (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
    X t = x₀ + (∫ u in (0 : ℝ)..t, b (X u)) + (w t - w 0)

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

theorem slab_local_record (ν g ε d : ℝ) {l r : ℝ → Face M → ℝ}
    (hl : Continuous l) (hr : Continuous r) (x₀ : Phase n M) :
    ∃ T > 0, ∃ X, IsRecord (slabDrift ν g ε) (fun t => bathKick d (l t) (r t)) x₀ T X :=
  localRecord ((smooth_slabDrift ν g ε).of_le (by simp)) (bathKick_continuous d hl hr) x₀

section Uniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {b : E → E} {w : ℝ → E} {x₀ : E} {T : ℝ} {X Y : ℝ → E}

private theorem IsRecord.deriv_sub_drive (hX : IsRecord b w x₀ T X) (hb : Continuous b)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun u => X u - (w u - w 0)) (b (X t)) (Ici t) t := by
  have hT := ht.1.trans ht.2.le
  let F := fun u : ℝ => b (X (projIcc 0 T hT u))
  have hF : Continuous F := (continuousOn_iff_continuous_restrict.mp
    (hb.comp_continuousOn hX.1)).comp continuous_projIcc
  have eqF (u) (hu : u ∈ Icc 0 T) : F u = b (X u) := by simp [F,projIcc_of_mem _ hu]
  have h := (intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=t)
    (hF.intervalIntegrable ..) hF.aestronglyMeasurable.stronglyMeasurableAtFilter
    hF.continuousAt).const_add x₀
  rw [eqF t ⟨ht.1,ht.2.le⟩] at h
  apply HasDerivWithinAt.mono_of_mem_nhdsWithin (t:=Icc 0 T) _ (Icc_mem_nhdsGE_of_mem ht)
  apply h.hasDerivWithinAt.congr_of_mem _ (show t ∈ Icc 0 T from ⟨ht.1,ht.2.le⟩)
  intro u hu
  rw [hX.2 u hu, add_sub_cancel_right]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hu.1]
  exact fun v hv => (eqF v ⟨hv.1,hv.2.trans hu.2⟩).symm

theorem IsRecord.eqOn [FiniteDimensional ℝ E] (hb : ContDiff ℝ 1 b) (hw : Continuous w)
    (hX : IsRecord b w x₀ T X) (hY : IsRecord b w x₀ T Y) :
    EqOn X Y (Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · let z := fun u => w u - w 0
    have hz : Continuous z := hw.sub continuous_const
    let U := fun t => X t - z t
    let V := fun t => Y t - z t
    obtain ⟨Rx,hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hX.1
    obtain ⟨Ry,hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hY.1
    let B := closedBall (0:E) (max Rx Ry)
    obtain ⟨K,hK⟩ := hb.contDiffOn.exists_lipschitzOnWith (s:=B) (by simp)
      (convex_closedBall ..) (isCompact_closedBall ..)
    let F := fun t (u : E) => b (u + z t)
    let S := fun t => (fun u => u + z t) ⁻¹' B
    have hUV : EqOn U V (Icc 0 T) := by
      apply ODE_solution_unique_of_mem_Icc_right (v:=F) (s:=S) (K:=K)
      · intro t _
        apply lipschitzOnWith_iff_dist_le_mul.mpr
        intro x hx y hy
        simpa [F, dist_eq_norm] using hK.dist_le_mul _ hx _ hy
      · exact hX.1.sub hz.continuousOn
      · intro t ht
        simpa [F,U] using hX.deriv_sub_drive hb.continuous ht
      · intro t ht
        change dist ((X t - z t) + z t) 0 ≤ max Rx Ry
        simpa using (hRx t ⟨ht.1,ht.2.le⟩).trans (le_max_left Rx Ry)
      · exact hY.1.sub hz.continuousOn
      · intro t ht
        simpa [F,V] using hY.deriv_sub_drive hb.continuous ht
      · intro t ht
        change dist ((Y t - z t) + z t) 0 ≤ max Rx Ry
        simpa using (hRy t ⟨ht.1,ht.2.le⟩).trans (le_max_right Rx Ry)
      · simp [U,V,z,hX.2 0 ⟨le_rfl,hT⟩, hY.2 0 ⟨le_rfl,hT⟩]
    intro t ht
    exact sub_left_inj.mp (hUV ht)
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hT)]

end Uniqueness

theorem slab_record_unique (ν g ε d : ℝ) {l r : ℝ → Face M → ℝ}
    (hl : Continuous l) (hr : Continuous r) {x₀ : Phase n M} {T : ℝ} {X Y : ℝ → Phase n M}
    (hX : IsRecord (slabDrift ν g ε) (fun t => bathKick d (l t) (r t)) x₀ T X)
    (hY : IsRecord (slabDrift ν g ε) (fun t => bathKick d (l t) (r t)) x₀ T Y) :
    EqOn X Y (Icc 0 T) :=
  hX.eqOn ((smooth_slabDrift ν g ε).of_le (by simp)) (bathKick_continuous d hl hr) hY

end
end SlabHeat3D
