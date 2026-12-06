import SlabHeat3D.PlanarPhase
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

abbrev ax := axis ex
abbrev ay := axis ey

theorem axis_expansion (d : Direction) : axis d=d.1 • ax+d.2 • ay := by
  simp [ax,ay,axis,ex,ey,Prod.smul_mk]

/-- Spatial derivatives at the reference point. The first slot of the
third tensor is the direction in which the Hessian is differentiated. -/
structure CubicAt (f : PlanePoint → ℝ) (p : PlanePoint) (k : ℝ) : Prop where
  smooth : ContDiffAt ℝ ⊤ f p
  xx : dir (dir f ax) ax p=0
  xy : dir (dir f ay) ax p=0
  yy : dir (dir f ay) ay p=0
  dxx : ∀ d, dir (dir (dir f ax) ax) (axis d) p=k*d.1
  dxy : ∀ d, dir (dir (dir f ay) ax) (axis d) p= -k*d.2
  dyy : ∀ d, dir (dir (dir f ay) ay) (axis d) p= -k*d.1

theorem polarize_plane {f : PlanePoint → ℝ} {p : PlanePoint} {k : ℝ}
    (hf : ContDiffAt ℝ ⊤ f p)
    (h : ∀ d, fderiv ℝ (fderiv ℝ f) p (axis d) (axis d)=0 ∧
      tensor3 f p (axis d) (axis d) (axis d)=k*harmonicCubic d.1 d.2) :
    CubicAt f p k := by
  have ep : axis (1,1)=ax+ay := by simp [axis,ax,ay,ex,ey]
  have em : axis (1,-1)=ax-ay := by simp [axis,ax,ay,ex,ey]
  have xx := (h ex).1
  have yy := (h ey).1
  change fderiv ℝ (fderiv ℝ f) p ax ax=0 at xx
  change fderiv ℝ (fderiv ℝ f) p ay ay=0 at yy
  have xy : fderiv ℝ (fderiv ℝ f) p ax ay=0 := by
    have e := (h (1,1)).1
    simp only [ep,map_add,ContinuousLinearMap.add_apply,xx,yy,
      hf.isSymmSndFDerivAt le_top ay ax] at e
    linarith only [e]
  have xxx : tensor3 f p ax ax ax=k := by
    simpa [ax,ex,harmonicCubic] using (h ex).2
  have yyy : tensor3 f p ay ay ay=0 := by
    simpa [ay,ey,harmonicCubic] using (h ey).2
  have plus := (h (1,1)).2
  have minus := (h (1,-1)).2
  rw [ep] at plus
  rw [em] at minus
  have yxx := (tensor_swap_outer hf ay ax ax).trans (tensor_swap_inner hf ax ay ax)
  have xyx := tensor_swap_inner hf ax ay ax
  have yxy := tensor_swap_outer hf ay ax ay
  have yyx := (tensor_swap_inner hf ay ay ax).trans yxy
  simp only [map_add,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    yxx,xyx,yxy,yyx,xxx,yyy,harmonicCubic] at plus minus
  have xxy : tensor3 f p ax ax ay=0 := by linarith only [plus,minus]
  have xyy : tensor3 f p ax ay ay= -k := by linarith only [plus,minus]
  refine ⟨hf,(dir_second hf _ _).trans xx,(dir_second hf _ _).trans xy,
    (dir_second hf _ _).trans yy,?_,?_,?_⟩
  all_goals
    intro d
    rw [dir_third hf,axis_expansion d,map_add,map_smul,map_smul]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      yxx,yxy,xxx,yyy,xxy,xyy,smul_eq_mul]
    ring

def centerScale (m : ℝ) := Real.sqrt (m+6)/6

theorem center_scale_pos {m : ℝ} (hm : 0<m) : 0<centerScale m := by
  unfold centerScale
  positivity

theorem actual_cubic_at {m : ℝ} (hm : 0<m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) : CubicAt (planar z) ((m,v),0) (centerScale m)⁻¹ := by
  apply polarize_plane (planar_smooth hm hs hr)
  intro d
  obtain ⟨e,g⟩ := planar_diagonal hm hs hr d
  refine ⟨e,g.trans ?_⟩
  unfold centerScale
  ring

end Dispersion

end
end SlabHeat3D
