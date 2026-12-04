import SlabHeat3D.PlaneFrame
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

def framedAngle (z e d k r : RealTriple) := z+planeFrame e d k r

def stationaryMap (z e d k : RealTriple) (p : AngularPoint) : AngularPoint :=
  (p.1,p.2.1,first p.1.1 p.1.2 (framedAngle z e d k p.2) e,
    first p.1.1 p.1.2 (framedAngle z e d k p.2) d)

theorem framed_smooth (z e d k : RealTriple) : ContDiff ℝ ⊤ (framedAngle z e d k) :=
  contDiff_const.add (frameCL e d k).contDiff

theorem joint_frequency {p : AngularPoint} (hm : 0<p.1.1) :
    ContDiffAt ℝ ⊤ (fun a : AngularPoint => wave a.1.1 a.2) p := by
  apply ContDiffAt.sqrt (f := fun a : AngularPoint => latticeEnergy a.1.1 a.2) _ (lattice_energy_pos hm p.2).ne'
  unfold latticeEnergy
  fun_prop

theorem joint_first {p : AngularPoint} (hm : 0<p.1.1) (e : RealTriple) :
    ContDiffAt ℝ ⊤ (fun a : AngularPoint => first a.1.1 a.1.2 a.2 e) p := by
  unfold first slope
  apply ContDiffAt.sub
  · apply ContDiffAt.div _ (joint_frequency hm) (wave_pos hm _).ne'
    unfold dot3 sine
    fun_prop
  · unfold dot3
    fun_prop

theorem joint_phase {p : AngularPoint} (hm : 0<p.1.1) :
    ContDiffAt ℝ ⊤ (fun a : AngularPoint => phase a.1.1 a.1.2 a.2) p := by
  exact (joint_frequency hm).sub (by unfold dot3; fun_prop)

theorem stationary_map_smooth {p : AngularPoint} (hm : 0<p.1.1) (z e d k : RealTriple) :
    ContDiffAt ℝ ⊤ (stationaryMap z e d k) p := by
  let P := fun a : AngularPoint => (a.1,framedAngle z e d k a.2)
  have s : ContDiffAt ℝ ⊤ P p :=
    contDiffAt_fst.prodMk ((framed_smooth z e d k).contDiffAt.comp p contDiffAt_snd)
  have g (u) := (joint_first (p := P p) hm u).comp p s
  exact contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk ((g e).prodMk (g d)))

theorem framed_deriv {z e d k : RealTriple} {r : ℝ → RealTriple} {t : ℝ} {u : RealTriple}
    (h : HasDerivAt r u t) :
    HasDerivAt (fun s => framedAngle z e d k (r s)) (planeFrame e d k u) t :=
  (((frameCL e d k).hasFDerivAt).comp_hasDerivAt t h).const_add z

theorem stationary_vertical {m : ℝ} (hm : 0<m) (v z e d k r : RealTriple) :
    HasDerivAt (fun t : ℝ => stationaryMap z e d k ((m,v),t • r))
      (0,r.1,second m z (planeFrame e d k r) e,second m z (planeFrame e d k r) d) 0 := by
  have a : HasDerivAt (fun t : ℝ => t • r) r 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const r
  have b := along_of_derivative (framed_deriv (z := z) (e := e) (d := d) (k := k) a)
  have c (u) := mixed_along hm b v u
  simp only [zero_smul,show framedAngle z e d k 0=z by simp [framedAngle] ] at c
  exact (hasDerivAt_const 0 (m,v)).prodMk
    ((along_of_derivative a).1.prodMk ((c e).prodMk (c d)))

end Dispersion

end
end SlabHeat3D
