import SlabHeat3D.FluxDerivative
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

def coordinate (d : Direction) : Prop := d=ex ∨ d=ey

def BoundedHessian (f : PlanePoint → ℝ) (s : ℝ) (p : PlanePoint) (r : ℝ) : Prop :=
  ∀ d e, coordinate d → coordinate e →
    |s*fderiv ℝ (fderiv ℝ f) p (axis d) (axis e)|≤3*r

theorem outer_hessian {f : PlanePoint → ℝ} {s : ℝ} {b : Control} {c : Control → Direction}
    (h : CubicAt f (b,0) s⁻¹) (hn : s≠0) (hc : Centered f s b c) :
    ∀ᶠ p in 𝓝 ((b,0) : PlanePoint),
      4*|meanCurv f s (p.1,c p.1)|≤‖p.2-c p.1‖ →
        BoundedHessian f s p ‖p.2-c p.1‖ := by
  filter_upwards [centered_matrix h hn hc (by norm_num : (0:ℝ)<1)] with p hP ht
  let d := p.2-c p.1
  let t := meanCurv f s (p.1,c p.1)
  have x : |d.1|≤‖d‖ := norm_fst_le d
  have y : |d.2|≤‖d‖ := norm_snd_le d
  have l : |t|≤‖d‖ := by change 4*|t|≤‖d‖ at ht; linarith only [ht,abs_nonneg t]
  obtain ⟨a,b',k,g⟩ := hP
  simp only [abs_le,one_mul] at a b' k g
  rw [abs_le] at x y l
  rintro _ _ (rfl|rfl) (rfl|rfl)
  all_goals
    rw [abs_le]
    dsimp only [ax,ay] at a b' k g
    unfold d t at *
    constructor <;> linarith only [a,b',k,g,x,y,l,norm_nonneg (p.2-c p.1)]

def slide (x d : Direction) (r : ℝ) := x+r • d

theorem slide_zero (x d : Direction) : slide x d 0=x := by simp [slide]

theorem along_slide {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Direction → F} {x : Direction} (hg : DifferentiableAt ℝ g x) (d : Direction) :
    HasDerivAt (fun r => g (slide x d r)) (fderiv ℝ g x d) 0 := by
  have e : HasDerivAt (slide x d) d 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x)
  have h := hg.hasFDerivAt
  rw [←slide_zero x d] at h
  simpa only [slide_zero,Function.comp_def] using h.comp_hasDerivAt 0 e

theorem along_plane {f : PlanePoint → ℝ} {u : Control} {x : Direction}
    (hf : ContDiffAt ℝ ⊤ f (u,x)) (d : Direction) :
    HasDerivAt (fun r => f (u,slide x d r)) (dir f (axis d) (u,x)) 0 := by
  have e : HasDerivAt (fun r => (u,slide x d r)) (axis d) 0 := by
    have a : HasDerivAt (slide x d) d 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x)
    exact (hasDerivAt_const 0 u).prodMk a
  have h := (hf.differentiableAt (by simp)).hasFDerivAt
  rw [←slide_zero x d] at h
  simpa only [slide_zero,Function.comp_def,dir] using h.comp_hasDerivAt 0 e

def component (f : PlanePoint → ℝ) (s : ℝ) (u : Control) (d x : Direction) :=
  s*dir f (axis d) (u,x)

theorem component_along {f : PlanePoint → ℝ} {u : Control} {x : Direction}
    (hf : ContDiffAt ℝ ⊤ f (u,x)) (s : ℝ) (d e : Direction) :
    HasDerivAt (fun r => component f s u e (slide x d r))
      (s*fderiv ℝ (fderiv ℝ f) (u,x) (axis d) (axis e)) 0 := by
  rw [←dir_second hf]
  exact (along_plane (dir_smooth hf _) d).const_mul s

end Dispersion

end
end SlabHeat3D
