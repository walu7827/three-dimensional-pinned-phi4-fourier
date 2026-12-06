import SlabHeat3D.CornerStrength
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem eval_fixed (g : E → E →L[ℝ] F) {p : E} (hg : DifferentiableAt ℝ g p) (u d : E) :
    fderiv ℝ (fun q => g q u) p d = fderiv ℝ g p d u := by
  have e := hg.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) u p)
  rw [e.fderiv]
  simp

variable {f : E → ℝ} {p : E}

def dir (f : E → ℝ) (u p : E) := fderiv ℝ f p u

theorem dir_smooth (hf : ContDiffAt ℝ ⊤ f p) (u : E) : ContDiffAt ℝ ⊤ (dir f u) p :=
  (hf.fderiv_right le_top).clm_apply contDiffAt_const

theorem dir_second (hf : ContDiffAt ℝ ⊤ f p) (u d : E) :
    dir (dir f u) d p = fderiv ℝ (fderiv ℝ f) p d u :=
  eval_fixed _ ((hf.fderiv_right (m := ⊤) le_top).differentiableAt (by simp)) _ _

abbrev tensor3 (f : E → ℝ) (p : E) := fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p

theorem dir_third (hf : ContDiffAt ℝ ⊤ f p) (u d e : E) :
    dir (dir (dir f u) d) e p = tensor3 f p e d u := by
  rw [dir_second (dir_smooth hf u)]
  have g : ContDiffAt ℝ ⊤ (fderiv ℝ f) p := hf.fderiv_right le_top
  have h : ContDiffAt ℝ ⊤ (fderiv ℝ (fderiv ℝ f)) p := g.fderiv_right le_top
  have eq : fderiv ℝ (dir f u) =ᶠ[𝓝 p] fun q => (fderiv ℝ (fderiv ℝ f) q).flip u := by
    filter_upwards [hf.eventually (by simp)] with q hq
    apply ContinuousLinearMap.ext
    intro w
    exact dir_second hq u w
  rw [eq.fderiv_eq]
  let k := fun q => (fderiv ℝ (fderiv ℝ f) q).flip u
  have h₁ : DifferentiableAt ℝ k p := by
    exact ((dir_smooth hf u).fderiv_right (m := ⊤) le_top).differentiableAt
      (by simp) |>.congr_of_eventuallyEq eq.symm
  have h₂ := h.differentiableAt (by simp)
  have h₃ := (h.clm_apply (contDiffAt_const (c := d))).differentiableAt (by simp)
  change fderiv ℝ k p e d=_
  rw [←eval_fixed k h₁]
  change fderiv ℝ (fun q => fderiv ℝ (fderiv ℝ f) q d u) p e=_
  rw [eval_fixed _ h₃,eval_fixed _ h₂]

theorem tensor_swap_outer (hf : ContDiffAt ℝ ⊤ f p) (u d e : E) :
    tensor3 f p u d e=tensor3 f p d u e := by
  have g : ContDiffAt ℝ ⊤ (fderiv ℝ f) p := hf.fderiv_right le_top
  exact DFunLike.congr_fun (g.isSymmSndFDerivAt le_top u d) e

theorem tensor_swap_inner (hf : ContDiffAt ℝ ⊤ f p) (u d e : E) :
    tensor3 f p u d e=tensor3 f p u e d := by
  have eq : dir (dir f e) d =ᶠ[𝓝 p] dir (dir f d) e := by
    filter_upwards [hf.eventually (by simp)] with q hq
    rw [dir_second hq,dir_second hq,hq.isSymmSndFDerivAt le_top d e]
  rw [←dir_third hf,←dir_third hf]
  exact DFunLike.congr_fun eq.fderiv_eq u

theorem ray_deriv (hf : ContDiffAt ℝ ⊤ f p) (d : E) :
    deriv (fun t : ℝ => f (p+t • d)) =ᶠ[𝓝 0] fun t => dir f d (p+t • d) := by
  have t : Tendsto (fun s : ℝ => p+s • d) (𝓝 0) (𝓝 p) := by
    simpa using (show Continuous (fun s : ℝ => p+s • d) by fun_prop).continuousAt (x := 0)
      |>.tendsto
  filter_upwards [t.eventually (hf.eventually (by simp))] with s h
  have e : HasDerivAt (fun r : ℝ => p+r • d) d s := by
    simpa using (((hasDerivAt_id' s).smul_const d).const_add p)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s e).deriv

theorem ray_jets (hf : ContDiffAt ℝ ⊤ f p) (d : E) :
    let g := fun t : ℝ => f (p+t • d)
    deriv (deriv g) 0=fderiv ℝ (fderiv ℝ f) p d d ∧
    deriv (deriv (deriv g)) 0=tensor3 f p d d d := by
  have e := (ray_deriv hf d).deriv.trans (ray_deriv (dir_smooth hf d) d)
  have g := e.deriv.trans (ray_deriv (dir_smooth (dir_smooth hf d) d) d)
  simpa only [zero_smul,add_zero,dir_second hf,dir_third hf] using
    And.intro e.eq_of_nhds g.eq_of_nhds

end

end Dispersion

end
end SlabHeat3D
