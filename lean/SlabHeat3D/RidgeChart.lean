import SlabHeat3D.GraphCoordinates
import SlabHeat3D.SignedSquares
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Filter

def squarePhase (f : LinePoint → ℝ) (i j : ℝ) (p : AngularPoint) :=
  f (foot p)+(i*p.2.2.1^2+j*p.2.2.2^2)

theorem compose_squares {b : Control} {z : RealTriple} {T U : AngularPoint → RealTriple}
    {F G : AngularPoint → AngularPoint} {f : LinePoint → ℝ} {i j : ℝ}
    (h : AnglePair b z T U) (a : FootInverse b F G)
    (eq : ∀ᶠ p in 𝓝 ((b,0) : AngularPoint), phase p.1.1 p.1.2 (T p)=squarePhase f i j (F p)) :
    ∃ V W, AnglePair b z V W ∧ ∀ᶠ p in 𝓝 ((b,0) : AngularPoint),
      phase p.1.1 p.1.2 (V p)=squarePhase f i j p := by
  let V := T ∘ G
  let W := fun p => (F (angleLift U p)).2
  have gu : angleLift U (b,z)=(b,0) := Prod.ext rfl h.center
  have su : ContDiffAt ℝ ⊤ (angleLift U) (b,z) := contDiffAt_fst.prodMk h.backward
  have lg : Tendsto G (𝓝 (b,0)) (𝓝 (b,0)) := by simpa only [a.center] using a.backward.continuousAt.tendsto
  have lu : Tendsto (angleLift U) (𝓝 (b,z)) (𝓝 (b,0)) := gu ▸ su.continuousAt.tendsto
  have back (p) (hp : F (G p)=p) : (G p).1=p.1 :=
    (a.preserve _).1.symm.trans (congrArg Prod.fst hp)
  refine ⟨V,W,⟨(show ContDiffAt ℝ ⊤ T (G (b,0)) by rw [a.center]; exact h.forward).comp _ a.backward,
    ((show ContDiffAt ℝ ⊤ F (angleLift U (b,z)) by rw [gu]; exact a.forward).comp _ su).snd,
    by simp [V,a.center,h.origin],by simp [W,gu,a.origin],?_,?_⟩,?_⟩
  · filter_upwards [a.right,lg.eventually h.left] with p hp l
    have e : angleLift V p=angleLift T (G p) := Prod.ext (back p hp).symm rfl
    have k : angleLift U (angleLift T (G p))=G p := Prod.ext rfl l
    unfold W
    rw [e,k,hp]
  · filter_upwards [h.right,lu.eventually a.left] with p hp l
    have e : angleLift W p=F (angleLift U p) := Prod.ext (a.preserve (angleLift U p)).1.symm rfl
    unfold V
    rw [Function.comp_apply,e,l]
    exact hp
  filter_upwards [a.right,lg.eventually eq] with p hp l
  rw [back p hp,hp] at l
  exact l

theorem ridge_chart {m : ℝ} (hm : 0<m) {v z e d k : RealTriple} {g : LinePoint → Direction}
    (hv : Stationary m v z) (a : RegularFrame m z e d k) (h : CriticalGraph (m,v) z e d k g) :
    ∃ i j : ℝ, i^2=1 ∧ j^2=1 ∧ ∃ T U, AnglePair (m,v) z T U ∧
      ∀ᶠ p in 𝓝 (((m,v),0) : AngularPoint),
        phase p.1.1 p.1.2 (T p)=squarePhase (ridgePhase z e d k g) i j p := by
  let Y := ridgeAngle z e d k g
  let Q := graphCoeff Y e d
  have center (l r) : Q l r ((m,v),0)=second m z l r/2 := by
    unfold Q graphCoeff graphDen
    rw [planeOffset_zero,show Y (foot ((m,v),0))=z from h.center]
    exact plane_center hv l r
  have n : Q e e ((m,v),0)≠0 := by rw [center]; exact div_ne_zero a.pivot two_ne_zero
  have det : Q e e ((m,v),0)*Q d d ((m,v),0)≠Q e d ((m,v),0)^2 := by
    simp only [center]
    intro eq
    apply a.minor
    rw [second_symm m z d e]
    linear_combination 4*eq
  have sm := graph_coeff_smooth hm h.angles e d
  obtain ⟨i,j,hi,hj,F,G,inv,split⟩ := signed_squares (sm e e) (sm e d) (sm d d) n det
  obtain ⟨U,pair⟩ := graph_coordinates a h
  refine ⟨i,j,hi,hj,compose_squares pair inv ?_⟩
  filter_upwards [graph_quadratic hm h,split] with p hp sp
  have fp : foot (F p)=foot p := Prod.ext (inv.preserve p).1 (inv.preserve p).2
  rw [hp,sp,squarePhase,fp]
end Dispersion

end
end SlabHeat3D
