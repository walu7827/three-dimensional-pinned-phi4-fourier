import SlabHeat3D.GraphQuadratic
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Filter

structure AnglePair (b : Control) (z : RealTriple) (T U : AngularPoint → RealTriple) : Prop where
  forward : ContDiffAt ℝ ⊤ T (b,0)
  backward : ContDiffAt ℝ ⊤ U (b,z)
  origin : T (b,0)=z
  center : U (b,z)=0
  left : ∀ᶠ p in 𝓝 ((b,0) : AngularPoint), U (angleLift T p)=p.2
  right : ∀ᶠ p in 𝓝 ((b,z) : AngularPoint), T (angleLift U p)=p.2

theorem graph_coordinates {m : ℝ} {v z e d k : RealTriple} {g : LinePoint → Direction}
    (f : RegularFrame m z e d k) (h : CriticalGraph (m,v) z e d k g) :
    ∃ U, AnglePair (m,v) z (graphShift (ridgeAngle z e d k g) e d) U := by
  let E := (LinearEquiv.ofBijective (planeFrame e d k) f.bij).toContinuousLinearEquiv
  let X := fun p : AngularPoint => E.symm (p.2-z)
  let U := fun p => ((X p).1,(X p).2-g (p.1,(X p).1))
  let T := graphShift (ridgeAngle z e d k g) e d
  have eq (p) : T p=z+E (p.2.1,g (foot p)+p.2.2) := by
    change z+(p.2.1 • k+planeSpan e d (g (foot p)))+planeSpan e d p.2.2=
      z+(p.2.1 • k+planeSpan e d (g (foot p)+p.2.2))
    rw [map_add,add_assoc,add_assoc]
  have zero : X ((m,v),z)=0 := by simp [X]
  have sx : ContDiff ℝ ⊤ X := E.symm.contDiff.comp (contDiff_snd.sub contDiff_const)
  have sg : ContDiffAt ℝ ⊤ g (((m,v),z).1,(X ((m,v),z)).1) := by rw [zero]; exact h.smooth
  refine ⟨U,⟨(h.angles.comp (f := foot) ((m,v),0) foot_smooth.contDiffAt).add
    (planeOffset_smooth e d).contDiffAt,sx.contDiffAt.fst.prodMk
      (sx.contDiffAt.snd.sub (sg.comp (f := fun p => (p.1,(X p).1)) _
        (contDiffAt_fst.prodMk sx.contDiffAt.fst))),?_,?_,?_,?_⟩⟩
  · change ridgeAngle z e d k g ((m,v),0)+planeOffset e d ((m,v),0)=_
    rw [h.center,planeOffset_zero,add_zero]
  · simp [U,zero,h.origin,Prod.ext_iff]
  · apply Eventually.of_forall
    intro p
    have back : X (angleLift T p)=(p.2.1,g (foot p)+p.2.2) := by
      change E.symm (T p-z)=_
      rw [eq,add_sub_cancel_left,E.symm_apply_apply]
    change U (angleLift T p)=_
    unfold U
    rw [back]
    change (p.2.1,g (foot p)+p.2.2-g (foot p))=_
    rw [add_sub_cancel_left,Prod.mk.eta]
  · apply Eventually.of_forall
    intro p
    change T (angleLift U p)=_
    rw [eq]
    change z+E ((X p).1,g (p.1,(X p).1)+((X p).2-g (p.1,(X p).1)))=_
    rw [add_comm (g _),sub_add_cancel,Prod.mk.eta]
    simp [X]
end Dispersion

end
end SlabHeat3D
