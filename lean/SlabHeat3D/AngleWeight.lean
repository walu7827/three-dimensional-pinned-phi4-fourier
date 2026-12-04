import SlabHeat3D.CornerChart
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

def angleWeight (χ : AngularPoint → ℝ) (T : AngularPoint → RealTriple)
    (a : AngularPoint → ℂ) (p : AngularPoint) :=
  (χ p : ℂ)*((|angleDet T p| : ℝ):ℂ)*a (angleLift T p)

def angleWave (u : Control) (t : ℝ) (a : AngularPoint → ℂ) (y : RealTriple) :=
  carrier t (phase u.1 u.2 y)*a (u,y)

variable {b : Control} {z : RealTriple} {δ η : ℝ}
  {T U : AngularPoint → RealTriple} {χ : AngularPoint → ℝ} {a : AngularPoint → ℂ}

theorem angle_weight_support : tsupport (angleWeight χ T a) ⊆ tsupport χ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_contra h
  exact hp (by simp [angleWeight,image_eq_zero_of_notMem_tsupport h])

theorem AngleWindow.weight (h : AngleWindow b z δ η T U χ) (ha : ContDiff ℝ 2 a) :
    FiberBox b δ (angleWeight χ T a) ∧ ContDiff ℝ 2 (angleWeight χ T a) := by
  refine ⟨⟨IsCompact.of_isClosed_subset h.compact (isClosed_tsupport _) angle_weight_support,
    fun p hp => h.inside p (angle_weight_support hp)⟩,?_⟩
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases k : p ∈ tsupport χ
  · obtain ⟨sm,d,_⟩ := h.chart p k
    have c : ContDiffAt ℝ 2 (angleLift T) p :=
      contDiffAt_fst.prodMk (sm.of_le (by simp))
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp p h.smooth.contDiffAt).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp p d)).mul (ha.contDiffAt.comp p c)
  exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (fun x => k (angle_weight_support x)))

theorem angle_wave_integrable (ha : ContDiff ℝ 2 a)
    (sub : tsupport a ⊆ Metric.ball (b,z) η) (u : Control) (t : ℝ) :
    Integrable (angleWave u t a) := by
  have cp : HasCompactSupport a := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) (sub.trans Metric.ball_subset_closedBall)
  have i : Isometry (fun r : RealTriple => (u,r)) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [Prod.dist_eq,dist_nonneg]
  have c : Continuous (fun y => carrier t (phase u.1 u.2 y)) := by
    unfold carrier phase wave latticeEnergy dot3
    fun_prop
  exact (c.mul (ha.continuous.comp i.continuous)).integrable_of_hasCompactSupport
    (cp.comp_isClosedEmbedding i.isClosedEmbedding).mul_left

theorem split_carrier (t f q : ℝ) :
    carrier t (f-q^2)=carrier t f*chirp t q := by
  unfold chirp osc carrier
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem AngleWindow.density (h : AngleWindow b z δ η T U χ)
    (sub : tsupport a ⊆ Metric.ball (b,z) η) (u : Control) (t : ℝ)
    (r : RealTriple) (hr : (u,r) ∈ tsupport χ) :
    |(fderiv ℝ (angleSlice T u) r).det| • angleWave u t a (angleSlice T u r)=
      splitWave z u t (chirp t) (angleWeight χ T a) r := by
  obtain ⟨_,_,left,eq⟩ := h.chart (u,r) hr
  have cut : (χ (u,r) : ℂ)*a (angleLift T (u,r))=a (angleLift T (u,r)) := by
    by_cases k : angleLift T (u,r) ∈ tsupport a
    · have one := (h.covers _ (Metric.mem_ball.mp (sub k))).2
      have back : angleLift U (angleLift T (u,r))=(u,r) := Prod.ext rfl left
      rw [back] at one
      simp [one]
    · simp [image_eq_zero_of_notMem_tsupport k]
  change |angleDet T (u,r)| • (carrier t (phase u.1 u.2 (T (u,r)))*a (angleLift T (u,r)))=_
  change phase u.1 u.2 (T (u,r))=planar z (u,r.2)-r.1^2 at eq
  rw [eq,split_carrier,Complex.real_smul]
  unfold splitWave planeCarrier angleWeight
  linear_combination -((|angleDet T (u,r)| : ℝ):ℂ)*carrier t (planar z (u,r.2))*chirp t r.1*cut

end Dispersion

end
end SlabHeat3D
