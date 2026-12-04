import SlabHeat3D.PathTensor
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

def levelTangent (e n : Direction) (b : ℝ → ℝ) (t : ℝ) := e+deriv b t • n

variable {F : Direction → ℝ} {y e n : Direction} {b : ℝ → ℝ}

theorem level_path_zero (h : NormalLevel F y e n b) : levelPath y e n b 0=y := by
  simp [levelPath,h.zero]

theorem level_path_data (hf : ContDiffAt ℝ ⊤ F y) (h : NormalLevel F y e n b) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      ContDiffAt ℝ ⊤ F (levelPath y e n b t) ∧
      HasDerivAt (levelPath y e n b) (levelTangent e n b t) t ∧
      HasDerivAt (levelTangent e n b) (deriv (deriv b) t • n) t ∧
      HasDerivAt b (deriv b t) t := by
  have a : ContDiffAt ℝ ⊤ (levelPath y e n b) 0 :=
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).add
      (h.smooth.smul contDiffAt_const)
  have k : ContDiffAt ℝ ⊤ F (levelPath y e n b 0) := (level_path_zero h).symm ▸ hf
  filter_upwards [a.continuousAt.tendsto.eventually (k.eventually (by simp)),
    h.smooth.eventually (by simp)] with t g s
  have u := (s.differentiableAt (by simp)).hasDerivAt
  have v := ((s.derivWithin (m := ⊤) le_top).differentiableAt (by simp)).hasDerivAt
  refine ⟨g,?_,(v.smul_const n).const_add e,u⟩
  simpa only [levelPath,levelTangent,one_smul] using
    ((((hasDerivAt_id' t).smul_const e).const_add y).add (u.smul_const n))

theorem level_orthogonal (hf : ContDiffAt ℝ ⊤ F y) (h : NormalLevel F y e n b) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      hess F (levelPath y e n b t) (levelTangent e n b t) n=0 := by
  have k : (fun t => dir F n (levelPath y e n b t)) =ᶠ[𝓝 0] fun _ => dir F n y := h.level
  filter_upwards [level_path_data hf h,k.deriv] with t a v
  exact (along_gradient a.1 a.2.1 n).deriv.symm.trans (v.trans (deriv_const _ _))

theorem level_first (hf : ContDiffAt ℝ ⊤ F y) (h : NormalLevel F y e n b) :
    deriv (levelPhase F y e n b) =ᶠ[𝓝 0] fun t => dir F e (levelPath y e n b t) := by
  filter_upwards [level_path_data hf h,h.level] with t a v
  have k := (((a.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t a.2.1).sub
    (a.2.2.2.const_mul (dir F n y))).deriv
  refine k.trans ?_
  rw [←v]
  simp [dir,levelTangent]
  ring

theorem level_second (hf : ContDiffAt ℝ ⊤ F y) (h : NormalLevel F y e n b) :
    deriv (deriv (levelPhase F y e n b)) =ᶠ[𝓝 0] fun t =>
      hess F (levelPath y e n b t) (levelTangent e n b t) (levelTangent e n b t) := by
  filter_upwards [(level_first hf h).deriv,level_path_data hf h,level_orthogonal hf h] with t k a v
  refine k.trans ((along_gradient a.1 a.2.1 e).deriv.trans ?_)
  let L := hess F (levelPath y e n b t) (levelTangent e n b t)
  change L e=L (e+deriv b t • n)
  have z : L n=0 := v
  rw [map_add,map_smul,z,smul_zero,add_zero]

theorem level_third (hf : ContDiffAt ℝ ⊤ F y) (h : NormalLevel F y e n b) :
    deriv (deriv (deriv (levelPhase F y e n b))) =ᶠ[𝓝 0] fun t =>
      let d := levelTangent e n b t
      tensor3 F (levelPath y e n b t) d d d := by
  filter_upwards [(level_second hf h).deriv,level_path_data hf h,level_orthogonal hf h] with t k a v
  refine k.trans ((along_quadratic a.1 a.2.1 a.2.2.1).deriv.trans ?_)
  rw [map_smul,v,smul_zero,mul_zero,add_zero]

end Dispersion

end
end SlabHeat3D
