import SlabHeat3D.PlanarCurvature
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

def locate (f : PlanePoint → ℝ) (s : ℝ) (p : PlanePoint) : PlanePoint :=
  (p.1,shape f s p)

structure Centered (f : PlanePoint → ℝ) (s : ℝ) (b : Control)
    (c : Control → Direction) : Prop where
  smooth : ContDiffAt ℝ ⊤ c b
  origin : c b=0
  zero : ∀ᶠ u in 𝓝 b, shape f s (u,c u)=0
  unique : ∀ᶠ p in 𝓝 ((b,0) : PlanePoint), shape f s p=0 → p.2=c p.1

variable {f : PlanePoint → ℝ} {s : ℝ} {b : Control}

theorem locate_regular (h : CubicAt f (b,0) s⁻¹) (hn : s≠0) :
    ContDiffAt ℝ ⊤ (locate f s) (b,0) ∧
    ∃ L : PlanePoint ≃L[ℝ] PlanePoint, HasFDerivAt (locate f s) L.toContinuousLinearMap (b,0) := by
  have g := shape_smooth h.smooth s
  refine ⟨contDiffAt_fst.prodMk g,?_⟩
  let D := fderiv ℝ (shape f s) (b,0)
  let L := (ContinuousLinearMap.fst ℝ Control Direction).prod D
  have inj : Function.Injective L := by
    intro x y e
    have a : x.1=y.1 := (congrArg Prod.fst e : (L x).1=(L y).1)
    have d : D x=D y := congrArg Prod.snd e
    have k : x-y=axis (x.2-y.2) := Prod.ext (sub_eq_zero.mpr a) rfl
    have eq : D (x-y)=0 := by rw [map_sub,d,sub_self]
    rw [k] at eq
    have t : x.2-y.2=0 := (curvature_derivative h hn _).1.symm.trans eq
    exact Prod.ext a (sub_eq_zero.mp t)
  have sur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur)
  exact ⟨e,hasFDerivAt_fst.prodMk (g.differentiableAt (by simp)).hasFDerivAt⟩

theorem moving_center (h : CubicAt f (b,0) s⁻¹) (hn : s≠0) :
    ∃ c, Centered f s b c := by
  obtain ⟨g,L,d⟩ := locate_regular h hn
  have nz : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have fix : locate f s (b,0)=(b,0) := Prod.ext rfl (curvature_zero h).1
  let inv := g.localInverse d nz
  have smooth : ContDiffAt ℝ ⊤ inv (b,0) := fix ▸ g.to_localInverse d nz
  have center : inv (b,0)=(b,0) := (congrArg inv fix).symm.trans (g.localInverse_apply_image d nz)
  have strict := g.hasStrictFDerivAt' d nz
  have right : ∀ᶠ q in 𝓝 (locate f s (b,0)), locate f s (inv q)=q :=
    strict.eventually_right_inverse
  rw [fix] at right
  have left : ∀ᶠ p in 𝓝 ((b,0) : PlanePoint), inv (locate f s p)=p :=
    strict.eventually_left_inverse
  let c := fun u => (inv (u,0)).2
  have a : ContDiffAt ℝ ⊤ (fun u => (u,(0:Direction))) b :=
    contDiffAt_id.prodMk contDiffAt_const
  refine ⟨c,(smooth.comp b a).snd,congrArg Prod.snd center,?_,?_⟩
  · filter_upwards [a.continuousAt.tendsto.eventually right] with u e
    have j : (inv (u,0)).1=u := congrArg Prod.fst e
    have k : shape f s (inv (u,0))=0 := congrArg Prod.snd e
    have t : (u,c u)=inv (u,0) := Prod.ext j.symm rfl
    rwa [t]
  · filter_upwards [left] with p e hp
    rw [locate,hp] at e
    exact (congrArg Prod.snd e).symm

theorem center_height (h : CubicAt f (b,0) s⁻¹) {c : Control → Direction}
    (hc : Centered f s b c) :
    ContDiffAt ℝ ⊤ (fun u => meanCurv f s (u,c u)) b ∧ meanCurv f s (b,c b)=0 := by
  have g : ContDiffAt ℝ ⊤ (meanCurv f s) (b,c b) := by
    rw [hc.origin]
    exact mean_smooth h.smooth s
  refine ⟨g.comp (f := fun u => (u,c u)) (g := meanCurv f s) b (contDiffAt_id.prodMk hc.smooth),?_⟩
  rw [hc.origin]
  exact (curvature_zero h).2

end Dispersion

end
end SlabHeat3D
