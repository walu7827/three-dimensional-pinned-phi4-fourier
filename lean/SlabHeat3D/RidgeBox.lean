import SlabHeat3D.TransferIntegral
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Set Filter

def ridgeRoom (b : Control) (δ : ℝ) (f : LinePoint → ℝ) (p : AngularPoint) : Prop :=
  dist p.1 b<δ ∧ |p.2.1|<δ ∧ |p.2.2.1|<1 ∧ |p.2.2.2|<1 ∧ ContinuousAt f (foot p)

theorem ridge_room {b : Control} {δ : ℝ} {f : LinePoint → ℝ}
    (hd : 0<δ) (sm : ContDiffAt ℝ ⊤ f (b,0)) :
    ∀ᶠ p in 𝓝 ((b,0) : AngularPoint), ridgeRoom b δ f p := by
  have a : ∀ᶠ p in 𝓝 ((b,0) : AngularPoint), dist p (b,0)<min δ 1 :=
    Metric.eventually_nhds_iff.mpr ⟨min δ 1,lt_min hd one_pos,fun _ h => h⟩
  filter_upwards [a,foot_smooth.continuous.continuousAt.tendsto.eventually
    (sm.eventually (by simp))] with p hp sp
  rw [Prod.dist_eq,max_lt_iff] at hp
  have k := hp.2
  simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,max_lt_iff,lt_min_iff] at k
  exact ⟨(lt_min_iff.mp hp.1).1,k.1.1,k.2.2.1,k.2.2.2,sp.continuousAt⟩

structure RidgeBox (b : Control) (δ : ℝ) (f : LinePoint → ℝ) (w : AngularPoint → ℂ) : Prop where
  compact : HasCompactSupport w
  inside : ∀ p ∈ tsupport w, ridgeRoom b δ f p

def axisD (r : Direction) (w : AngularPoint → ℂ) (p : AngularPoint) :=
  fderiv ℝ w p (0,0,r)

variable {b : Control} {δ : ℝ} {f : LinePoint → ℝ} {w : AngularPoint → ℂ}

theorem RidgeBox.axis (h : RidgeBox b δ f w) (r : Direction) : RidgeBox b δ f (axisD r w) := by
  have sub : tsupport (axisD r w) ⊆ tsupport w := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro p hp
    by_contra k
    exact hp (by rw [axisD,fderiv_of_notMem_tsupport ℝ k]; rfl)
  exact ⟨IsCompact.of_isClosed_subset h.compact (isClosed_tsupport _) sub,fun p hp => h.inside p (sub hp)⟩

theorem axis_smooth {n l : WithTop ℕ∞} (sm : ContDiff ℝ n w) (le : l+1≤n) (r : Direction) :
    ContDiff ℝ l (axisD r w) :=
  (sm.fderiv_right le).clm_apply contDiff_const

theorem RidgeBox.out (h : RidgeBox b δ f w) {p : AngularPoint} (a : ¬ridgeRoom b δ f p) :
    w p=0 := image_eq_zero_of_notMem_tsupport (fun hp => a (h.inside _ hp))

def planeWave (u : Control) (s : ℝ) (L R : ℝ → ℂ) (w : AngularPoint → ℂ) (x : Direction) :=
  L x.1*(R x.2*w (u,s,x))

def ridgeWave (f : LinePoint → ℝ) (u : Control) (t : ℝ) (L R : ℝ → ℂ)
    (w : AngularPoint → ℂ) (r : RealTriple) :=
  carrier t (f (u,r.1))*planeWave u r.1 L R w r.2

theorem plane_integrable (h : RidgeBox b δ f w) (sm : Continuous w)
    (u : Control) (s : ℝ) {L R : ℝ → ℂ} (l : Continuous L) (r : Continuous R) :
    Integrable (planeWave u s L R w) := by
  have i : Isometry (fun x : Direction => (u,s,x)) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [Prod.dist_eq,dist_nonneg]
  exact ((l.comp continuous_fst).mul ((r.comp continuous_snd).mul (sm.comp i.continuous))).integrable_of_hasCompactSupport
    (h.compact.comp_isClosedEmbedding i.isClosedEmbedding).mul_left.mul_left

theorem ridge_integrable (h : RidgeBox b δ f w) (sm : Continuous w)
    (u : Control) (t : ℝ) {L R : ℝ → ℂ} (l : Continuous L) (r : Continuous R) :
    Integrable (ridgeWave f u t L R w) := by
  have i : Isometry (fun x : RealTriple => (u,x)) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [Prod.dist_eq,dist_nonneg]
  have k : HasCompactSupport (ridgeWave f u t L R w) :=
    (h.compact.comp_isClosedEmbedding i.isClosedEmbedding).mul_left.mul_left.mul_left
  apply Continuous.integrable_of_hasCompactSupport _ k
  rw [continuous_iff_continuousAt]
  intro x
  by_cases a : (u,x) ∈ tsupport w
  · have c : Continuous (carrier t) := by unfold carrier; fun_prop
    have d := (h.inside _ a).2.2.2.2
    exact (c.continuousAt.comp (d.comp (f := fun y : RealTriple => (u,y.1))
      (continuousAt_const.prodMk continuousAt_fst))).mul
        ((l.continuousAt.comp continuousAt_snd.fst).mul
          ((r.continuousAt.comp continuousAt_snd.snd).mul (sm.continuousAt.comp i.continuous.continuousAt)))
  apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [i.continuous.continuousAt.tendsto.eventually
    (notMem_tsupport_iff_eventuallyEq.mp a)] with p hp
  change w (u,p)=0 at hp
  simp [ridgeWave,planeWave,hp]
end Dispersion

end
end SlabHeat3D
