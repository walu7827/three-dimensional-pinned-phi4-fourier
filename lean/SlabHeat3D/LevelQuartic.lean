import SlabHeat3D.LevelDerivatives
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

variable {F : Direction → ℝ} {y e n : Direction} {b : ℝ → ℝ}

/-- These identities hold along the graph. The fixed normal slope is
removed from the phase, so the formula also works at nonzero slope. -/
theorem level_jet (hf : ContDiffAt ℝ ⊤ F y) (h : NormalLevel F y e n b) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      let x := levelPath y e n b t
      let d := levelTangent e n b t
      let H := hess F x n n
      let M := tensor3 F x d d n
      let φ := levelPhase F y e n b
      hess F x d n=0 ∧
      deriv (deriv b) t*H= -M ∧
      deriv (deriv (deriv φ)) t=tensor3 F x d d d ∧
      (H≠0 → deriv (deriv (deriv (deriv φ))) t=tensor4 F x d d d d-3*M^2/H) := by
  have k : (fun t => hess F (levelPath y e n b t) (levelTangent e n b t) n) =ᶠ[𝓝 0]
      fun _ => 0 := level_orthogonal hf h
  filter_upwards [level_path_data hf h,k,k.deriv,level_third hf h,(level_third hf h).deriv]
    with t a v w c q
  intro x d H M φ
  have m := (along_mixed a.1 a.2.1 a.2.2.1 n).deriv.symm.trans
    (w.trans (deriv_const _ _))
  rw [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul] at m
  have p : deriv (deriv b) t*H= -M := by
    change M+deriv (deriv b) t*H=0 at m
    linarith only [m]
  refine ⟨v,p,c,fun hn => q.trans ((along_cubic a.1 a.2.1 a.2.2.1).deriv.trans ?_)⟩
  rw [map_smul,smul_eq_mul]
  change tensor4 F x d d d d+3*(deriv (deriv b) t*M)=_
  rw [show deriv (deriv b) t= -M/H from (eq_div_iff hn).mpr p]
  ring

theorem level_at_origin (hf : ContDiffAt ℝ ⊤ F y) (h : NormalLevel F y e n b)
    (hn : hess F y n n≠0) :
    let d := e+deriv b 0 • n
    let φ := levelPhase F y e n b
    deriv b 0= -(hess F y e n)/hess F y n n ∧
    deriv (deriv (deriv φ)) 0=tensor3 F y d d d ∧
    deriv (deriv (deriv (deriv φ))) 0=tensor4 F y d d d d-
      3*(tensor3 F y d d n)^2/hess F y n n := by
  have k := (level_jet hf h).self_of_nhds
  dsimp only at k
  rw [level_path_zero h] at k
  refine ⟨(eq_div_iff hn).mpr ?_,k.2.2.1,k.2.2.2 hn⟩
  have a := k.1
  rw [levelTangent,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul] at a
  linarith only [a]

end Dispersion

end
end SlabHeat3D
