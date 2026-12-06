import SlabHeat3D.PatchOrder
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

def orderAt (j : Bool) (s : ℝ) (φ : ℝ → ℝ) (t : ℝ) : Prop :=
  if j then 1/16≤|s*deriv (deriv (deriv φ)) t|
  else 1/512≤|s*deriv (deriv (deriv (deriv φ))) t|

theorem shift_order (φ : ℝ → ℝ) (t C s : ℝ) (j : Bool)
    (h : orderBound j s (fun r => φ (t+r)+C)) : orderAt j s φ t := by
  have a (f : ℝ → ℝ) : deriv (fun r => f (t+r))=fun r => deriv f (t+r) :=
    funext (fun _ => deriv_comp_const_add _ _ _)
  unfold orderBound at h
  unfold orderAt
  simpa only [deriv_add_const',a,add_zero] using h

theorem shifted_path (y e n : Direction) (b : ℝ → ℝ) (t r : ℝ) :
    levelPath (levelPath y e n b t) e n (fun v => b (t+v)-b t) r=levelPath y e n b (t+r) := by
  unfold levelPath
  rw [add_smul,sub_smul]
  abel

/-- Apply one patch order at every point of any smooth graph contained
in it. The domain may be any open interval or open subset of the line. -/
theorem order_along_level {F : Direction → ℝ} {y e n : Direction} {s L : ℝ}
    {j : Bool} {V : Set Direction}
    (h : ∀ z ∈ V, ∀ b, NormalLevel F z e n b → orderBound j s (levelPhase F z e n b))
    {I : Set ℝ} (hi : IsOpen I) {b : ℝ → ℝ}
    (hb : ∀ t ∈ I, ContDiffAt ℝ ⊤ b t)
    (inside : ∀ t ∈ I, levelPath y e n b t ∈ V)
    (level : ∀ t ∈ I, dir F n (levelPath y e n b t)=L) :
    ∀ t ∈ I, orderAt j s (fun r => F (levelPath y e n b r)-L*b r) t := by
  intro t ht
  let B := fun r => b (t+r)-b t
  let z := levelPath y e n b t
  have eq : dir F n z=L := level t ht
  have tr : ContDiffAt ℝ ⊤ (fun r : ℝ => t+r) 0 := contDiffAt_const.add contDiffAt_id
  have g : NormalLevel F z e n B := by
    refine ⟨by simp [B],?_,?_⟩
    · have a : ContDiffAt ℝ ⊤ b (t+0) := by simpa using hb t ht
      exact (a.comp 0 tr).sub contDiffAt_const
    · have k : ∀ᶠ r : ℝ in 𝓝 0, t+r ∈ I :=
        tr.continuousAt.tendsto.eventually (hi.mem_nhds (by simpa))
      filter_upwards [k] with r hr
      rw [eq,show levelPath z e n B r=levelPath y e n b (t+r) from shifted_path _ _ _ _ _ _]
      exact level _ hr
  apply shift_order _ _ (L*b t)
  have k := h z (inside t ht) B g
  have a : levelPhase F z e n B=fun r => (F (levelPath y e n b (t+r))-L*b (t+r))+L*b t := by
    funext r
    rw [levelPhase,eq,show levelPath z e n B r=levelPath y e n b (t+r) from shifted_path _ _ _ _ _ _]
    unfold B
    ring
  rwa [a] at k

end Dispersion

end
end SlabHeat3D
