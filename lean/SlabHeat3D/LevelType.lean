import SlabHeat3D.LevelQuartic
import SlabHeat3D.BoxNormal
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

/-- The two estimates used after choosing a coordinate with nonzero
normal curvature. No bound on the affine part of the phase is required. -/
structure JetComparison (F : Direction → ℝ) (s : ℝ) (y : Direction) (ε : ℝ) : Prop where
  smooth : ContDiffAt ℝ ⊤ F y
  cubic : ∀ n d : Direction, ‖n‖≤25 → ‖d‖≤25 →
    |s*tensor3 F y n d d-cubicForm n d|≤ε
  quartic : ∀ d : Direction, ‖d‖≤25 → |s*tensor4 F y d d d d|≤ε

private theorem keep_gap {a b : ℝ} (h : |a-b|≤1/1024) (k : 1/8≤|b|) :
    1/16≤|a| := by
  have t := abs_sub_le b a 0
  rw [sub_zero,sub_zero,abs_sub_comm b a] at t
  linarith only [h,k,t]

theorem box_corrected_gap {F : Direction → ℝ} {s p : ℝ} {y e n : Direction}
    (hs : 0<s) (h : JetComparison F s y (1/1024)) (a : GoodNormal F s y e n)
    (hp : |p|≤24) :
    let d := e+p • n
    1/16≤|s*tensor3 F y d d d| ∨
    1/512≤|s*(tensor4 F y d d d d-3*(tensor3 F y d d n)^2/hess F y n n)| := by
  intro d
  obtain ⟨hn,hd⟩ := shear_size a.axes hp
  have nz := normal_nonzero a
  have eq : s*(tensor4 F y d d d d-3*(tensor3 F y d d n)^2/hess F y n n)=
      s*tensor4 F y d d d d-3*(s*tensor3 F y n d d)^2/(s*hess F y n n) := by
    rw [tensor_swap_inner h.smooth d d n,tensor_swap_outer h.smooth d n d]
    field_simp
  rw [eq]
  apply corrected_gap (mul_ne_zero hs.ne' nz) a.upper (h.quartic d hd)
  exact (shear_cubic_gap a.axes p).imp (keep_gap (h.cubic d d hd hd))
    (keep_gap (h.cubic n d hn hd))

def LevelType (F : Direction → ℝ) (s : ℝ) (y e n : Direction) (b : ℝ → ℝ) : Prop :=
  let φ := levelPhase F y e n b
  1/16≤|s*deriv (deriv (deriv φ)) 0| ∨
  1/512≤|s*deriv (deriv (deriv (deriv φ))) 0|

theorem actual_level_type {F : Direction → ℝ} {s : ℝ} {y e n : Direction} {b : ℝ → ℝ}
    (hs : 0<s) (h : JetComparison F s y (1/1024)) (a : GoodNormal F s y e n)
    (g : NormalLevel F y e n b) : |deriv b 0|≤24 ∧ LevelType F s y e n b := by
  obtain ⟨p,c,q⟩ := level_at_origin h.smooth g (normal_nonzero a)
  have hp : |deriv b 0|≤24 := p.symm ▸ normal_slope a hs
  refine ⟨hp,?_⟩
  unfold LevelType
  dsimp only
  rw [c,q]
  exact box_corrected_gap hs h a hp

/-- A true stationary normal graph requires no linear correction. -/
theorem stationary_level_type {F : Direction → ℝ} {s : ℝ} {y e n : Direction} {b : ℝ → ℝ}
    (hs : 0<s) (h : JetComparison F s y (1/1024)) (a : GoodNormal F s y e n)
    (g : NormalLevel F y e n b) (z : dir F n y=0) :
    let φ := fun t => F (levelPath y e n b t)
    1/16≤|s*deriv (deriv (deriv φ)) 0| ∨
    1/512≤|s*deriv (deriv (deriv (deriv φ))) 0| := by
  have eq : levelPhase F y e n b=fun t => F (levelPath y e n b t) := by
    funext t
    simp [levelPhase,z]
  have k := (actual_level_type hs h a g).2
  unfold LevelType at k
  rwa [eq] at k

end Dispersion

end
end SlabHeat3D
