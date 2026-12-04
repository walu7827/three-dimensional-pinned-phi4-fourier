import SlabHeat3D.ZoomTensor
import SlabHeat3D.NormalLevel
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter
open scoped JetNorm
set_option maxHeartbeats 1200000

variable {F : Direction → ℝ} {g d : ℝ → Direction} {t : ℝ} {a : Direction}

theorem along_gradient (hf : ContDiffAt ℝ ⊤ F (g t)) (hg : HasDerivAt g (d t) t)
    (n : Direction) :
    HasDerivAt (fun r => dir F n (g r)) (hess F (g t) (d t) n) t := by
  have h := ((dir_smooth hf n).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hg
  rw [←dir_second hf n (d t)]
  exact h

theorem along_mixed (hf : ContDiffAt ℝ ⊤ F (g t)) (hg : HasDerivAt g (d t) t)
    (hd : HasDerivAt d a t) (n : Direction) :
    HasDerivAt (fun r => hess F (g r) (d r) n)
      (tensor3 F (g t) (d t) (d t) n+hess F (g t) a n) t := by
  have k : ContDiffAt ℝ ⊤ (hess F) (g t) :=
    (hf.fderiv_right (m := ⊤) le_top).fderiv_right le_top
  have e := (((k.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hg).clm_apply hd
    ).clm_apply (hasDerivAt_const t n)
  simpa only [Function.comp_apply,ContinuousLinearMap.add_apply,map_zero,add_zero] using e

theorem along_quadratic (hf : ContDiffAt ℝ ⊤ F (g t)) (hg : HasDerivAt g (d t) t)
    (hd : HasDerivAt d a t) :
    HasDerivAt (fun r => hess F (g r) (d r) (d r))
      (tensor3 F (g t) (d t) (d t) (d t)+2*hess F (g t) (d t) a) t := by
  have k : ContDiffAt ℝ ⊤ (hess F) (g t) :=
    (hf.fderiv_right (m := ⊤) le_top).fderiv_right le_top
  have e := (((k.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hg).clm_apply hd
    ).clm_apply hd
  simp only [Function.comp_apply,ContinuousLinearMap.add_apply] at e
  rw [show hess F (g t) a (d t)=hess F (g t) (d t) a from
    hf.isSymmSndFDerivAt le_top a (d t),add_assoc,←two_mul] at e
  exact e

theorem along_cubic (hf : ContDiffAt ℝ ⊤ F (g t)) (hg : HasDerivAt g (d t) t)
    (hd : HasDerivAt d a t) :
    HasDerivAt (fun r => tensor3 F (g r) (d r) (d r) (d r))
      (tensor4 F (g t) (d t) (d t) (d t) (d t)+3*tensor3 F (g t) (d t) (d t) a) t := by
  have k := third_smooth hf
  have h : HasDerivAt (fun r => thirdMap F (g r) (d r))
      (tensor4 F (g t) (d t) (d t)+thirdMap F (g t) a) t := by
    refine HasDerivAt.clm_apply (G := Direction →L[ℝ] Direction →L[ℝ] ℝ) (c := thirdMap F ∘ g) (c' := tensor4 F (g t) (d t)) ?_ hd
    exact (k.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hg
  have e := (h.clm_apply hd).clm_apply hd
  simp only [ContinuousLinearMap.add_apply,thirdMap] at e
  rw [tensor_swap_outer hf a (d t) (d t),tensor_swap_inner hf (d t) a (d t)] at e
  convert e using 1
  ring

end Dispersion

end
end SlabHeat3D
