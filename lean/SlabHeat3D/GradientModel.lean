import SlabHeat3D.CurvatureRegions
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

def reflectPlane (d : Direction) : Direction →L[ℝ] Direction :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (d.1 • X-d.2 • Y).prod ((-d.2) • X-d.1 • Y)

theorem reflect_apply (d u : Direction) :
    reflectPlane d u=(d.1*u.1-d.2*u.2,-d.2*u.1-d.1*u.2) := rfl

theorem reflect_lower (d u : Direction) :
    ‖d‖*‖u‖≤2*‖reflectPlane d u‖ := by
  let w := reflectPlane d u
  have e : w.1^2+w.2^2=(d.1^2+d.2^2)*(u.1^2+u.2^2) := by
    simp only [w,reflect_apply]
    ring
  have a := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le w) 2
  have b := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le w) 2
  simp only [Real.norm_eq_abs,sq_abs] at a b
  have l := mul_le_mul (plane_norm_sq d) (plane_norm_sq u) (sq_nonneg _) (by positivity)
  change ‖d‖*‖u‖≤2*‖w‖
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [e,a,b,l,sq_nonneg ‖w‖]

def planeGrad (f : PlanePoint → ℝ) (s : ℝ) (b : Control) (x : Direction) : Direction :=
  (s*dir f ax (b,x),s*dir f ay (b,x))

theorem gradient_derivative {f : PlanePoint → ℝ} {b : Control} {x : Direction}
    (hf : ContDiffAt ℝ ⊤ f (b,x)) (s : ℝ) :
    DifferentiableAt ℝ (planeGrad f s b) x ∧
    ∀ u : Direction, let H := fderiv ℝ (fderiv ℝ f) (b,x)
                     fderiv ℝ (planeGrad f s b) x u=
        (s*H ax ax*u.1+s*H ay ax*u.2,s*H ax ay*u.1+s*H ay ay*u.2) := by
  have i := (hasFDerivAt_const (𝕜 := ℝ) b x).prodMk (hasFDerivAt_id x)
  have a := ((dir_smooth hf ax).differentiableAt (by simp)).hasFDerivAt
  have d := ((dir_smooth hf ay).differentiableAt (by simp)).hasFDerivAt
  have e := ((a.const_mul s).prodMk (d.const_mul s)).comp x i
  refine ⟨e.differentiableAt,?_⟩
  intro u
  have g : fderiv ℝ (planeGrad f s b) x=
      ((s • fderiv ℝ (dir f ax) (b,x)).prod (s • fderiv ℝ (dir f ay) (b,x))).comp
        ((0 : Direction →L[ℝ] Control).prod (ContinuousLinearMap.id ℝ Direction)) := e.fderiv
  rw [g]
  change (s*dir (dir f ax) (axis u) (b,x),s*dir (dir f ay) (axis u) (b,x))=_
  rw [dir_second hf,dir_second hf,axis_expansion u]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  congr 1 <;> ring

theorem row_bound (a b : ℝ) (u : Direction) :
    |a*u.1+b*u.2|≤(|a|+|b|)*‖u‖ := by
  rw [add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le u) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_snd_le u) (abs_nonneg _))

end Dispersion

end
end SlabHeat3D
