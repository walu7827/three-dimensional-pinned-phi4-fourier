import SlabHeat3D.PlanarDecay
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set Filter

/-- The angle variables in split coordinates are ordered as (q,X).
The mass and velocity are parameters, never integration variables. -/
structure FiberBox (b : Control) (δ : ℝ) (w : AngularPoint → ℂ) : Prop where
  compact : HasCompactSupport w
  inside : ∀ p ∈ tsupport w, |p.2.1|<1 ∧ dist (p.1,p.2.2) (b,0)<δ

def crossD (w : AngularPoint → ℂ) (p : AngularPoint) :=
  fderiv ℝ w p (0,1,0)

variable {b : Control} {δ : ℝ} {w : AngularPoint → ℂ}

theorem cross_support : tsupport (crossD w) ⊆ tsupport w := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_contra h
  exact hp (by rw [crossD,fderiv_of_notMem_tsupport ℝ h]; rfl)

theorem FiberBox.cross (h : FiberBox b δ w) : FiberBox b δ (crossD w) :=
  ⟨IsCompact.of_isClosed_subset h.compact (isClosed_tsupport _) cross_support,
    fun p hp => h.inside p (cross_support hp)⟩

theorem cross_smooth (h : ContDiff ℝ 2 w) : ContDiff ℝ 1 (crossD w) :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem cross_deriv (h : ContDiff ℝ 2 w) (u : Control) (x : Direction) (q : ℝ) :
    HasDerivAt (fun r => w (u,r,x)) (crossD w (u,q,x)) q := by
  have k : HasDerivAt (fun r : ℝ => (u,r,x)) (0,1,0) q :=
    (hasDerivAt_const q u).prodMk ((hasDerivAt_id' q).prodMk (hasDerivAt_const q x))
  exact (h.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt q k

theorem FiberBox.slice (h : FiberBox b δ w) (sm : ContDiff ℝ 1 w) :
    ∃ A : ℝ, 0<A ∧ ∀ (u : Control) (q : ℝ), PatchAmplitude b δ u A (fun x => w (u,q,x)) := by
  obtain ⟨B,k⟩ := h.compact.exists_bound_of_continuous sm.continuous
  obtain ⟨M,d⟩ := (h.compact.fderiv ℝ).exists_bound_of_continuous (sm.continuous_fderiv one_ne_zero)
  refine ⟨1+|B|+|M|,by positivity,?_⟩
  intro u q
  have i : Isometry (fun x : Direction => (u,q,x)) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [Prod.dist_eq,dist_nonneg]
  refine ⟨sm.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)),
    h.compact.comp_isClosedEmbedding i.isClosedEmbedding,fun x hx =>
      (h.inside _ (tsupport_comp_subset_preimage w i.continuous hx)).2,?_,?_⟩
  · intro x _
    linarith only [k (u,q,x),le_abs_self B,abs_nonneg M]
  intro x _ n hn
  have a := (sm.differentiable one_ne_zero _).hasFDerivAt.comp x
    ((hasFDerivAt_const u x).prodMk ((hasFDerivAt_const q x).prodMk (hasFDerivAt_id x)))
  erw [a.fderiv]
  change ‖fderiv ℝ w (u,q,x) (0,0,n)‖≤_
  have v : ‖((0,0,n):AngularPoint)‖=1 := by
    rcases hn with rfl|rfl <;> simp [ex,ey,Prod.norm_def]
  apply ((fderiv ℝ w (u,q,x)).le_opNorm _).trans
  rw [v,mul_one]
  linarith only [d (u,q,x),le_abs_self M,abs_nonneg B]

end Dispersion

end
end SlabHeat3D
