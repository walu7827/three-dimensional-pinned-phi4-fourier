import SlabHeat3D.TransverseParts
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set Filter

def splitWave (z : RealTriple) (u : Control) (t : ℝ) (H : ℝ → ℂ)
    (w : AngularPoint → ℂ) (r : RealTriple) :=
  planeCarrier (planar z) u t r.2*(H r.1*w (u,r))

variable {b : Control} {δ : ℝ} {w : AngularPoint → ℂ} {z : RealTriple} {u : Control} {t : ℝ}

theorem split_integrable (h : FiberBox b δ w) (sm : Continuous w)
    (good : ∀ x : Direction, dist (u,x) (b,0)<δ → ContinuousAt (planeCarrier (planar z) u t) x)
    {H : ℝ → ℂ} (c : Continuous H) : Integrable (splitWave z u t H w) := by
  have i : Isometry (fun r : RealTriple => (u,r)) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [Prod.dist_eq,dist_nonneg]
  have cp : HasCompactSupport (fun r => w (u,r)) := h.compact.comp_isClosedEmbedding i.isClosedEmbedding
  have k : HasCompactSupport (splitWave z u t H w) := cp.mul_left.mul_left
  apply Continuous.integrable_of_hasCompactSupport _ k
  rw [continuous_iff_continuousAt]
  intro r
  by_cases a : (u,r) ∈ tsupport w
  · exact ((good _ (h.inside _ a).2).comp continuousAt_snd).mul
      ((c.continuousAt.comp continuousAt_fst).mul (sm.continuousAt.comp i.continuous.continuousAt))
  apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [i.continuous.continuousAt.tendsto.eventually
    (notMem_tsupport_iff_eventuallyEq.mp a)] with p hp
  change w (u,p)=0 at hp
  simp [splitWave,hp]

/-- Move the transverse derivative onto the actual amplitude before
taking the planar integral. Both orders are justified on the full space. -/
theorem split_identity (h : FiberBox b δ w) (sm : ContDiff ℝ 2 w)
    (good : ∀ x : Direction, dist (u,x) (b,0)<δ → ContinuousAt (planeCarrier (planar z) u t) x) :
    (∫ r, splitWave z u t (chirp t) w r)=
      -(∫ q : ℝ, chirpInt t q*(∫ x, planarWave z u t (fun y => crossD w (u,q,y)) x)) := by
  have i := split_integrable h sm.continuous good (chirp_cont t)
  have j := split_integrable h.cross (cross_smooth sm).continuous good (chirp_int_cont t)
  have k : (∫ r, splitWave z u t (chirp t) w r)=
      -(∫ r, splitWave z u t (chirpInt t) (crossD w) r) := by
    erw [integral_prod_symm _ i,integral_prod_symm _ j,←integral_neg]
    congr 1
    funext x
    simp only [splitWave,integral_const_mul,transverse_parts h sm,mul_neg]
  erw [k,integral_prod _ j]
  congr 2
  funext q
  rw [←integral_const_mul]
  congr 1
  funext x
  exact mul_left_comm _ _ _

end Dispersion

end
end SlabHeat3D
