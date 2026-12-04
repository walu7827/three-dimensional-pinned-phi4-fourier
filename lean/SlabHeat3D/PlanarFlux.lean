import SlabHeat3D.OuterHessian
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

def planeCarrier (f : PlanePoint → ℝ) (u : Control) (t : ℝ) (x : Direction) :=
  carrier t (f (u,x))

def quotientField (f : PlanePoint → ℝ) (s a : ℝ) (u : Control) (d x : Direction) :=
  component f s u d x/gradDen a (planeGrad f s u) x

def planeField (f : PlanePoint → ℝ) (s a t : ℝ) (u : Control) (d x : Direction) :=
  multiplier s t (f (u,x)) (quotientField f s a u d x)

variable {f : PlanePoint → ℝ} {s a t r A : ℝ} {u : Control} {x : Direction}

theorem den_pos (ha : 0<a) (G : Direction → Direction) (x : Direction) : 0<gradDen a G x :=
  lt_of_lt_of_le (by positivity : 0<a^4) (grad_den_low a G x).1

theorem field_smooth (hf : ContDiffAt ℝ ⊤ f (u,x)) (ha : 0<a) (s t : ℝ) (d : Direction) :
    ContDiffAt ℝ 1 (planeCarrier f u t) x ∧ ContDiffAt ℝ 1 (planeField f s a t u d) x := by
  have i : ContDiffAt ℝ 1 (fun y : Direction => (u,y)) x := contDiffAt_const.prodMk contDiffAt_id
  have g : ContDiffAt ℝ 1 (fun y => f (u,y)) x := (hf.of_le le_top).comp x i
  have k (e : Direction) : ContDiffAt ℝ 1 (component f s u e) x :=
    contDiffAt_const.mul (((dir_smooth hf (axis e)).of_le le_top).comp x i)
  have h : ContDiffAt ℝ 1 (gradDen a (planeGrad f s u)) x :=
    (contDiffAt_const.add ((k ex).pow 2)).add ((k ey).pow 2)
  have q : ContDiffAt ℝ 1 (quotientField f s a u d) x := (k d).div h (den_pos ha _ _).ne'
  have cast {v : Direction → ℝ} (hv : ContDiffAt ℝ 1 v x) :
      ContDiffAt ℝ 1 (fun y => (v y:ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hv
  have e : ContDiffAt ℝ 1 (planeCarrier f u t) x :=
    ((cast (contDiffAt_const.mul g)).mul contDiffAt_const).cexp
  exact ⟨e,(e.mul contDiffAt_const).mul (cast q)⟩

theorem quotient_along (hf : ContDiffAt ℝ ⊤ f (u,x)) (hr : 0<r) (ha : 0<a)
    (hb : BoundedHessian f s (u,x) r) {d : Direction} (hd : coordinate d) :
    let q := fun v => quotientField f s a u d (slide x d v)
    let B := min (gradDen a (planeGrad f s u) x) (r^4)
    |q 0|≤r^2/B ∧ ∃ l, HasDerivAt q l 0 ∧ |l|≤15*r/B := by
  have e := ratio_along hr ha (component_along hf s d d) (component_along hf s d ex)
    (component_along hf s d ey) (hb d d hd hd) (hb d ex hd (Or.inl rfl))
    (hb d ey hd (Or.inr rfl)) (by rcases hd with rfl|rfl <;> simp)
  dsimp only at e
  rw [slide_zero] at e
  dsimp only
  rw [slide_zero]
  exact e

theorem field_error (hf : ContDiffAt ℝ ⊤ f (u,x)) (hr : 0<r) (ha : 0<a)
    (hs : 0<s) (ht : 0<t) (hA : 0≤A) (hb : BoundedHessian f s (u,x) r)
    {d : Direction} (hd : coordinate d) {b : Direction → ℂ} (db : ContDiff ℝ 1 b)
    (bb : ‖b x‖≤A) (bd : ‖fderiv ℝ b x d‖≤A/r) :
    let D := gradDen a (planeGrad f s u) x
    let g := component f s u d x
    ‖partialFlux (b*planeField f s a t u d) d x-
      b x*planeCarrier f u t x*((g*(g/D):ℝ):ℂ)‖≤16*s*A/t*r/min D (r^4) := by
  obtain ⟨l,j,dj,k⟩ := quotient_along hf hr ha hb hd
  have v := along_slide (db.differentiable one_ne_zero x) d
  have p := along_plane hf d
  have e := multiplier_along hs ht hr (lt_min (den_pos ha (planeGrad f s u) x)
    (by positivity : 0<r^4)) hA v p dj (by rwa [slide_zero]) bd l k
  obtain ⟨w,dw,h⟩ := e
  have g := (field_smooth hf ha s t d).2
  have z := along_slide ((db.contDiffAt.mul g).differentiableAt one_ne_zero) d
  have eq : fderiv ℝ (b*planeField f s a t u d) x d=w := z.unique dw
  simp only [slide_zero] at h
  dsimp only
  rw [partialFlux,eq]
  exact h

end Dispersion

end
end SlabHeat3D
