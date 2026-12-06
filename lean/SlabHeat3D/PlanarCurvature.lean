import SlabHeat3D.PlanarPolarization
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

/-- Normalized traceless part. The minus sign on the off-diagonal makes
the spatial derivative at the reference point the identity. -/
def shape (f : PlanePoint → ℝ) (s : ℝ) (p : PlanePoint) : Direction :=
  ((s/2)*(dir (dir f ax) ax p-dir (dir f ay) ay p),(-s)*dir (dir f ay) ax p)

def meanCurv (f : PlanePoint → ℝ) (s : ℝ) (p : PlanePoint) :=
  (s/2)*(dir (dir f ax) ax p+dir (dir f ay) ay p)

def planeDet (f : PlanePoint → ℝ) (p : PlanePoint) :=
  let H := fderiv ℝ (fderiv ℝ f) p
  H ax ax*H ay ay-H ax ay*H ay ax

variable {f : PlanePoint → ℝ} {p : PlanePoint} {s : ℝ}

theorem curvature_entries (hf : ContDiffAt ℝ ⊤ f p) (s : ℝ) :
    let H := fderiv ℝ (fderiv ℝ f) p
    let a := shape f s p
    let t := meanCurv f s p
    s*H ax ax=t+a.1 ∧ s*H ay ay=t-a.1 ∧ s*H ax ay= -a.2 ∧ s*H ay ax= -a.2 := by
  simp only [shape,meanCurv,dir_second hf,hf.isSymmSndFDerivAt le_top ay ax]
  constructor
  · ring
  refine ⟨?_,?_,?_⟩ <;> ring

theorem determinant_identity (hf : ContDiffAt ℝ ⊤ f p) (s : ℝ) :
    s^2*planeDet f p=meanCurv f s p^2-(shape f s p).1^2-(shape f s p).2^2 := by
  simp only [planeDet,shape,meanCurv,dir_second hf,hf.isSymmSndFDerivAt le_top ay ax]
  ring

theorem shape_smooth (hf : ContDiffAt ℝ ⊤ f p) (s : ℝ) :
    ContDiffAt ℝ ⊤ (shape f s) p := by
  have a := dir_smooth (dir_smooth hf ax) ax
  have b := dir_smooth (dir_smooth hf ay) ay
  have c := dir_smooth (dir_smooth hf ay) ax
  exact (contDiffAt_const.mul (a.sub b)).prodMk (contDiffAt_const.mul c)

theorem mean_smooth (hf : ContDiffAt ℝ ⊤ f p) (s : ℝ) :
    ContDiffAt ℝ ⊤ (meanCurv f s) p :=
  contDiffAt_const.mul ((dir_smooth (dir_smooth hf ax) ax).add
    (dir_smooth (dir_smooth hf ay) ay))

theorem curvature_zero (h : CubicAt f p s⁻¹) :
    shape f s p=0 ∧ meanCurv f s p=0 := by
  simp [shape,meanCurv,h.xx,h.xy,h.yy]

theorem curvature_derivative (h : CubicAt f p s⁻¹) (hn : s≠0) (d : Direction) :
    fderiv ℝ (shape f s) p (axis d)=d ∧ fderiv ℝ (meanCurv f s) p (axis d)=0 := by
  have a := ((dir_smooth (dir_smooth h.smooth ax) ax).differentiableAt (by simp)).hasFDerivAt
  have b := ((dir_smooth (dir_smooth h.smooth ay) ay).differentiableAt (by simp)).hasFDerivAt
  have c := ((dir_smooth (dir_smooth h.smooth ay) ax).differentiableAt (by simp)).hasFDerivAt
  have e := ((a.sub b).const_mul (s/2)).prodMk (c.const_mul (-s))
  have g := (a.add b).const_mul (s/2)
  have ex := h.dxx d
  have ey := h.dyy d
  have ez := h.dxy d
  change fderiv ℝ (dir (dir f ax) ax) p (axis d)=_ at ex
  change fderiv ℝ (dir (dir f ay) ay) p (axis d)=_ at ey
  change fderiv ℝ (dir (dir f ay) ax) p (axis d)=_ at ez
  simp only [Pi.sub_apply] at e
  simp only [Pi.add_apply] at g
  unfold shape meanCurv
  rw [e.fderiv,g.fderiv]
  simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,smul_eq_mul,ex,ey,ez]
  refine ⟨Prod.ext ?_ ?_,?_⟩
  all_goals field_simp <;> ring

end Dispersion

end
end SlabHeat3D
