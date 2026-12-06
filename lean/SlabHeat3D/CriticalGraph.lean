import SlabHeat3D.StationaryInverse
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

abbrev LinePoint := Control × ℝ

def ridgeAngle (z e d k : RealTriple) (g : LinePoint → Direction) (p : LinePoint) :=
  framedAngle z e d k (p.2,g p)

def ridgePhase (z e d k : RealTriple) (g : LinePoint → Direction) (p : LinePoint) :=
  phase p.1.1 p.1.2 (ridgeAngle z e d k g p)

structure CriticalGraph (b : Control) (z e d k : RealTriple) (g : LinePoint → Direction) : Prop where
  origin : g (b,0)=0
  smooth : ContDiffAt ℝ ⊤ g (b,0)
  critical : ∀ᶠ p in 𝓝 ((b,0) : LinePoint),
    first p.1.1 p.1.2 (ridgeAngle z e d k g p) e=0 ∧
    first p.1.1 p.1.2 (ridgeAngle z e d k g p) d=0

variable {m : ℝ} {v z e d k : RealTriple} {g : LinePoint → Direction}

theorem critical_graph (hm : 0<m) (hv : Stationary m v z) (h : HessianPlane m z e d)
    (k : RealTriple) : ∃ g, CriticalGraph (m,v) z e d k g := by
  obtain ⟨inv,zero,sm,right⟩ := stationary_inverse hm hv h k
  let i := fun p : LinePoint => (p.1,p.2,(0:Direction))
  have si : ContDiffAt ℝ ⊤ i (((m,v),0) : LinePoint) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
  let g := fun p => (inv (i p)).2.2
  refine ⟨g,⟨congrArg (fun x : AngularPoint => x.2.2) zero,
    (sm.comp (f := i) _ si).snd.snd,?_⟩⟩
  filter_upwards [si.continuousAt.tendsto.eventually right] with p hp
  have a : (inv (i p)).1=p.1 := congrArg Prod.fst hp
  have t : (inv (i p)).2.1=p.2 := congrArg (fun x : AngularPoint => x.2.1) hp
  have eq : inv (i p)=(p.1,p.2,g p) := Prod.ext a (Prod.ext t rfl)
  rw [eq] at hp
  exact ⟨congrArg (fun x : AngularPoint => x.2.2.1) hp,congrArg (fun x : AngularPoint => x.2.2.2) hp⟩

theorem CriticalGraph.center (h : CriticalGraph (m,v) z e d k g) :
    ridgeAngle z e d k g ((m,v),0)=z := by
  unfold ridgeAngle framedAngle
  simp only [h.origin,show ((0,0):RealTriple)=0 from rfl,map_zero,add_zero]

theorem CriticalGraph.angles (h : CriticalGraph (m,v) z e d k g) :
    ContDiffAt ℝ ⊤ (ridgeAngle z e d k g) ((m,v),0) :=
  (framed_smooth z e d k).contDiffAt.comp _ (contDiffAt_snd.prodMk h.smooth)

theorem CriticalGraph.phase_smooth (h : CriticalGraph (m,v) z e d k g) (hm : 0<m) :
    ContDiffAt ℝ ⊤ (ridgePhase z e d k g) ((m,v),0) := by
  let P := fun p : LinePoint => (p.1,ridgeAngle z e d k g p)
  exact (joint_phase (p := P ((m,v),0)) hm).comp (f := P) _ (contDiffAt_fst.prodMk h.angles)

theorem ridge_derivative {b : Control} {t : ℝ}
    (sm : ContDiffAt ℝ ⊤ g (b,t)) :
    HasDerivAt (fun s => ridgeAngle z e d k g (b,s))
      (planeFrame e d k (1,deriv (fun s => g (b,s)) t)) t := by
  have i : ContDiffAt ℝ ⊤ (fun s => g (b,s)) t :=
    sm.comp (f := fun s => (b,s)) t (contDiffAt_const.prodMk contDiffAt_id)
  exact framed_deriv ((hasDerivAt_id' t).prodMk (i.differentiableAt (by simp)).hasDerivAt)

end Dispersion

end
end SlabHeat3D
