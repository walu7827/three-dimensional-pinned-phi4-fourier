import SlabHeat3D.SquareField
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set Filter
namespace SquarePatch
variable {F : Direction → ℝ} {s ρ L : ℝ} {y o e n : Direction} {j : Bool}
  (H : SquarePatch F s y ρ o e n j L)
include H

theorem glue_root {g : ℝ → ℝ} {x : ℝ} (hx : |x|<L/512)
    (root : ∀ t, |t|<L/512 → |g t|≤L/4 ∧ dir F n (frame o e n t (g t))=0) :
    ContDiffAt ℝ ⊤ g x := by
  have p := H.pos
  obtain ⟨a,z⟩ := root x hx
  obtain ⟨b,hb⟩ := H.patch.exists_level _ (H.room x (g x) (by linarith) (by linarith))
  have sub : ContDiffAt ℝ ⊤ (fun t : ℝ => t-x) x := by fun_prop
  have k : ContDiffAt ℝ ⊤ (fun t => g x+b (t-x)) x :=
    contDiffAt_const.add ((show ContDiffAt ℝ ⊤ b (x-x) by simpa using hb.smooth).comp (f := fun t => t-x) x sub)
  refine k.congr_of_eventuallyEq ?_
  have near : ∀ᶠ t in 𝓝 x, |g x+b (t-x)|<L :=
    k.continuousAt.abs.eventually_lt continuousAt_const (by simp only [sub_self,hb.zero,add_zero]; linarith)
  have dom : ∀ᶠ t in 𝓝 x, |t|<L/512 := continuousAt_id.abs.eventually_lt continuousAt_const hx
  have lim : Tendsto (fun t : ℝ => t-x) (𝓝 x) (𝓝 0) := by simpa using sub.continuousAt.tendsto
  filter_upwards [near,dom,lim.eventually hb.level] with t ht hd eq
  obtain ⟨d,der,_,low,_⟩ := H.field_line (show |t|≤L by linarith)
  obtain ⟨bt,zt⟩ := root t hd
  change dir F n (frame (frame o e n x (g x)) e n (t-x) (b (t-x)))=_ at eq
  rw [frame_shift,add_sub_cancel,z] at eq
  apply square_unique der low (show |g t|≤L by linarith) ht.le
  rw [zt,eq]

theorem strip_graph (hs : 0<s) (small : |s*dir F n (frame o e n 0 0)|<L/64) :
    ∃ g, LevelSegment F (typePatch y ρ) o e n g 0 (-(L/1024)) (L/1024) ∧
      (∀ x ∈ Icc (-(L/1024)) (L/1024), L/1024+|g x|≤L/2) ∧
      ∀ x ∈ Icc (-(L/1024)) (L/1024), ∀ q ∈ Icc (-(L/2)) (L/2),
        levelPath o e n g x+q • n ∈ typePatch y ρ := by
  have p := H.pos
  choose! g a z using (fun x hx => H.near_root hs small (x := x) hx)
  have sub : Icc (-(L/1024)) (L/1024) ⊆ {x : ℝ | |x|<L/512} :=
    fun _ hx => (abs_le.mpr hx).trans_lt (by linarith)
  refine ⟨g,⟨_,isOpen_lt continuous_abs continuous_const,sub,
    fun _ hx => H.glue_root hx (fun t ht => ⟨a t ht,z t ht⟩),?_,z⟩,?_,?_⟩
  · intro x hx
    change |x|<L/512 at hx
    exact H.room x (g x) (by linarith) ((a x hx).trans (by linarith))
  · intro x hx
    linarith only [p,a x (sub hx)]
  · intro x hx q hq
    unfold levelPath
    rw [add_assoc (o+x • e),←add_smul]
    exact H.room x _ ((abs_le.mpr hx).trans (by linarith))
      ((abs_add_le _ _).trans (by linarith only [p,a x (sub hx),abs_le.mpr hq]))
end SquarePatch

end Dispersion

end
end SlabHeat3D
