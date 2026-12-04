import SlabHeat3D.FixedBoxIntegrals
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set Filter

def frame (o e n : Direction) (x y : ℝ) := o+x • e+y • n

theorem frame_norm {e n : Direction} (h : axesPair e n) (o : Direction) (x y : ℝ) :
    ‖frame o e n x y-o‖=max |x| |y| := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [frame,ex,ey,Prod.norm_def,max_comm]

theorem frame_shift (o e n : Direction) (x y u v : ℝ) :
    frame (frame o e n x y) e n u v=frame o e n (x+u) (y+v) := by
  unfold frame
  rw [add_smul,add_smul]
  abel

/-- A full square with its surrounding room for the normal graph. -/
structure SquarePatch (F : Direction → ℝ) (s : ℝ) (y : Direction) (ρ : ℝ)
    (o e n : Direction) (j : Bool) (L : ℝ) : Prop where
  pos : 0<L
  patch : OscPatch F s (typePatch y ρ) e n j
  axes : axesPair e n
  room : ∀ x z : ℝ, |x|≤L → |z|≤L → frame o e n x z ∈ typePatch y ρ

theorem square_patch {F : Direction → ℝ} {s ρ : ℝ} {y o e n : Direction} {j : Bool}
    (hp : 0<ρ) (h : OscPatch F s (typePatch y ρ) e n j)
    (ho : ‖o‖≤1) (near : ‖o-y‖<ρ/2) :
    SquarePatch F s y ρ o e n j (min 1 (ρ/2)) := by
  have mem : o ∈ typePatch y ρ := ⟨by linarith,by linarith⟩
  have a := (h.normal o mem).axes
  refine ⟨by positivity,h,a,?_⟩
  intro x z hx hz
  have k : ‖frame o e n x z-o‖≤min 1 (ρ/2) := by
    rw [frame_norm a]
    exact max_le hx hz
  have b := le_min_iff.mp k
  exact ⟨by linarith only [b.1,ho,norm_le_norm_sub_add (frame o e n x z) o],
    by linarith only [b.2,near,norm_sub_le_norm_sub_add_norm_sub (frame o e n x z) o y]⟩

theorem along_normal_field {F : Direction → ℝ} {s : ℝ} {o n v : Direction} {x : ℝ}
    (h : ContDiffAt ℝ ⊤ F (o+x • v)) :
    HasDerivAt (fun t : ℝ => s*dir F n (o+t • v)) (s*hess F (o+x • v) v n) x := by
  have d : HasDerivAt (fun t : ℝ => o+t • v) v x := by
    simpa only [one_smul] using (((hasDerivAt_id' x).smul_const v).const_add o)
  exact (along_gradient (g := fun t : ℝ => o+t • v) (d := fun _ => v) h d n).const_mul s

end Dispersion

end
end SlabHeat3D
