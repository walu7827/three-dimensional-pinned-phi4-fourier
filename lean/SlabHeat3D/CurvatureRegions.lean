import SlabHeat3D.CenteredEstimates
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

theorem plane_norm_sq (d : Direction) : ‖d‖^2≤d.1^2+d.2^2 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total |d.1| |d.2| with h|h
  · rw [max_eq_right h,sq_abs]
    linarith only [sq_nonneg d.1]
  · rw [max_eq_left h,sq_abs]
    linarith only [sq_nonneg d.2]

variable {f : PlanePoint → ℝ} {s : ℝ} {b : Control} {c : Control → Direction}

/-- The outer determinant is uniformly negative after division by
the squared distance. The inner trace keeps the sign of the center. -/
theorem curvature_regions (h : CubicAt f (b,0) s⁻¹) (hn : s≠0) (hc : Centered f s b c) :
    ∀ᶠ p in 𝓝 ((b,0) : PlanePoint),
      let r := ‖p.2-c p.1‖
      let t := meanCurv f s (p.1,c p.1)
      (4*|t|≤r → s^2*planeDet f p≤ -(r^2/2)) ∧
      (r≤4*|t| → |meanCurv f s p-t|≤|t|/2 ∧ |t|≤2*|meanCurv f s p|) := by
  filter_upwards [centered_estimates h hn hc (by norm_num : (0:ℝ)<1/8),
    h.smooth.eventually (by simp)] with p e g
  let d := p.2-c p.1
  let r := ‖d‖
  let t := meanCurv f s (p.1,c p.1)
  let a := shape f s p
  let u := meanCurv f s p
  have ea : ‖a-d‖≤1/8*r := e.1
  have et : |u-t|≤1/8*r := e.2
  have er : 0≤r := norm_nonneg _
  have lb : 7*r/8≤‖a‖ := by
    have l : r≤‖a-d‖+‖a‖ := by
      simpa [r,add_comm] using norm_sub_le a (a-d)
    linarith only [ea,l]
  constructor
  · intro outer
    change 4*|t|≤r at outer
    have ub : |u|≤3*r/8 := by
      have l : |u|≤|u-t|+|t| := by simpa using abs_sub_le u t 0
      linarith only [l,et,outer]
    have sq₁ := pow_le_pow_left₀ (by positivity : 0≤7*r/8) lb 2
    have sq₂ := pow_le_pow_left₀ (abs_nonneg u) ub 2
    rw [sq_abs] at sq₂
    rw [determinant_identity g]
    change u^2-a.1^2-a.2^2≤ -(r^2/2)
    linarith only [sq₁,sq₂,plane_norm_sq a,sq_nonneg r]
  · intro inner
    change r≤4*|t| at inner
    change |u-t|≤|t|/2 ∧ |t|≤2*|u|
    have l : |t|≤|u-t|+|u| := by
      simpa only [sub_zero,abs_sub_comm t u] using abs_sub_le t u 0
    constructor <;> linarith only [l,et,inner]

/-- A nonzero inner radius precludes rank zero everywhere on that ball.
If the central height vanishes, the entire punctured patch is outer. -/
theorem singular_band (h : CubicAt f (b,0) s⁻¹) (hn : s≠0) (hc : Centered f s b c) :
    ∀ᶠ p in 𝓝 ((b,0) : PlanePoint), planeDet f p=0 → p.2≠c p.1 →
      ‖p.2-c p.1‖<4*|meanCurv f s (p.1,c p.1)| ∧
      0 < |meanCurv f s p| := by
  filter_upwards [curvature_regions h hn hc] with p e det ne
  have r := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have l : ‖p.2-c p.1‖<4*|meanCurv f s (p.1,c p.1)| := by
    by_contra! ge
    have t := e.1 ge
    rw [det] at t
    linarith only [t,sq_pos_of_pos r]
  exact ⟨l,by linarith only [r,l,(e.2 l.le).2]⟩

end Dispersion

end
end SlabHeat3D
