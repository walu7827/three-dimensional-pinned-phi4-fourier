import SlabHeat3D.PlaneDifference
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Filter

def foot (p : AngularPoint) : LinePoint := (p.1,p.2.1)
def planeOffset (e d : RealTriple) (p : AngularPoint) := planeSpan e d p.2.2
def graphShift (Y : LinePoint → RealTriple) (e d : RealTriple) (p : AngularPoint) :=
  Y (foot p)+planeOffset e d p
def graphDen (Y : LinePoint → RealTriple) (e d : RealTriple) (p : AngularPoint) :=
  planeDen p.1.1 p.1.2 (Y (foot p)) (planeOffset e d p)
def graphCoeff (Y : LinePoint → RealTriple) (e d l r : RealTriple) (p : AngularPoint) :=
  planeNum p.1.2 (Y (foot p)) (planeOffset e d p) l r/graphDen Y e d p

variable {m : ℝ} {v z e d k : RealTriple} {g : LinePoint → Direction}
  {Y : LinePoint → RealTriple}

theorem foot_smooth : ContDiff ℝ ⊤ foot := by unfold foot; fun_prop

theorem planeOffset_smooth (e d : RealTriple) : ContDiff ℝ ⊤ (planeOffset e d) :=
  (planeSpan e d).toContinuousLinearMap.contDiff.comp (contDiff_snd.snd)

theorem planeOffset_zero (b : Control) (e d : RealTriple) : planeOffset e d (b,0)=0 :=
  map_zero (planeSpan e d)

theorem graph_den_pos (hm : 0<m) (Y : LinePoint → RealTriple) (v e d : RealTriple) :
    0<graphDen Y e d ((m,v),0) := by
  simp only [graphDen,planeOffset_zero,planeDen,add_zero,dot3,Prod.fst_zero,Prod.snd_zero,mul_zero]
  exact add_pos (wave_pos hm _) (wave_pos hm _)

theorem graph_den_smooth (hm : 0<m) (h : ContDiffAt ℝ ⊤ Y ((m,v),0)) (e d : RealTriple) :
    ContDiffAt ℝ ⊤ (graphDen Y e d) ((m,v),0) := by
  let p : AngularPoint := ((m,v),0)
  have a := h.comp (f := foot) p foot_smooth.contDiffAt
  have b := (planeOffset_smooth e d).contDiffAt (x := p)
  have w {f : AngularPoint → RealTriple} (s : ContDiffAt ℝ ⊤ f p) :
      ContDiffAt ℝ ⊤ (fun x => wave x.1.1 (f x)) p :=
    (joint_frequency (p := (p.1,f p)) hm).comp (f := fun x => (x.1,f x)) p (contDiffAt_fst.prodMk s)
  exact ((w (a.add b)).add (w a)).add
    (show ContDiffAt ℝ ⊤ (fun x : AngularPoint => dot3 x.1.2 (planeOffset e d x)) p by unfold dot3; fun_prop)

theorem graph_coeff_smooth (hm : 0<m) (h : ContDiffAt ℝ ⊤ Y ((m,v),0))
    (e d l r : RealTriple) : ContDiffAt ℝ ⊤ (graphCoeff Y e d l r) ((m,v),0) := by
  let p : AngularPoint := ((m,v),0)
  have a := h.comp (f := foot) p foot_smooth.contDiffAt
  have b := (planeOffset_smooth e d).contDiffAt (x := p)
  have zero : planeOffset e d p=0 := planeOffset_zero _ _ _
  have x := cosine_weight_smooth a.fst b.fst (congrArg Prod.fst zero)
  have y := cosine_weight_smooth a.snd.fst b.snd.fst (congrArg (fun q : RealTriple => q.2.1) zero)
  have z' := cosine_weight_smooth a.snd.snd b.snd.snd (congrArg (fun q : RealTriple => q.2.2) zero)
  unfold graphCoeff planeNum
  apply ContDiffAt.div _ (graph_den_smooth hm h e d) (graph_den_pos hm _ _ _ _).ne'
  refine (((x.mul contDiffAt_const).mul contDiffAt_const).add
    ((y.mul contDiffAt_const).mul contDiffAt_const) |>.add
      ((z'.mul contDiffAt_const).mul contDiffAt_const)).sub ?_
  unfold dot3
  fun_prop

theorem graph_quadratic (hm : 0<m) (h : CriticalGraph (m,v) z e d k g) :
    let Y := ridgeAngle z e d k g
    let Q := graphCoeff Y e d
    ∀ᶠ p in 𝓝 (((m,v),0) : AngularPoint),
      phase p.1.1 p.1.2 (graphShift Y e d p)=ridgePhase z e d k g (foot p)+
        (Q e e p*p.2.2.1^2+2*Q e d p*p.2.2.1*p.2.2.2+Q d d p*p.2.2.2^2) := by
  intro Y Q
  have a := continuousAt_const.eventually_lt (graph_den_smooth hm h.angles e d).continuousAt
    (graph_den_pos hm _ _ _ _)
  have b : ∀ᶠ p in 𝓝 (((m,v),0) : AngularPoint), 0<p.1.1 :=
    continuousAt_const.eventually_lt continuousAt_fst.fst hm
  filter_upwards [a,b,foot_smooth.continuous.continuousAt.tendsto.eventually h.critical] with p den pos crit
  have f := first_frame p.1.1 p.1.2 (Y (foot p)) e d k (0,p.2.2)
  change first _ _ _ ((0:ℝ) • k+planeOffset e d p)=_ at f
  change first p.1.1 p.1.2 (Y (foot p)) e=0 ∧ first p.1.1 p.1.2 (Y (foot p)) d=0 at crit
  simp only [zero_smul,zero_add,zero_mul,crit.1,crit.2,mul_zero] at f
  have eq := plane_difference pos f
  have ex := plane_expansion p.1.2 (Y (foot p)) (planeOffset e d p) e d p.2.2.1 p.2.2.2
  have eq' : phase p.1.1 p.1.2 (graphShift Y e d p)-ridgePhase z e d k g (foot p)=
      (planeNum p.1.2 (Y (foot p)) (planeOffset e d p) e e*p.2.2.1^2+
       2*planeNum p.1.2 (Y (foot p)) (planeOffset e d p) e d*p.2.2.1*p.2.2.2+
       planeNum p.1.2 (Y (foot p)) (planeOffset e d p) d d*p.2.2.2^2)/graphDen Y e d p :=
    (eq_div_iff den.ne').mpr (eq.trans ex)
  rw [sub_eq_iff_eq_add.mp eq']
  unfold Q graphCoeff
  ring
end Dispersion

end
end SlabHeat3D
