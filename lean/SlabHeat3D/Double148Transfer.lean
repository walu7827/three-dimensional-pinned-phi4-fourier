import SlabHeat3D.Double148Remove
import SlabHeat3D.Double148Total
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

/-- Removing a vanishing signed integral changes the norm of the
middle error by at most its modulus. Keep the size limsup for the
same prescribed list, even before a separate bound on that list. -/
theorem limsupTransfer148 {x y e : ℕ → ℝ} (a : ∀ n,0≤x n) (b : ∀ n,0≤y n)
    (t : Tendsto e atTop (𝓝 0)) (d : ∀ᶠ n in atTop,|x n-y n|≤e n) :
    limsup x atTop=limsup y atTop := by
  let U := fun f : ℕ → ℝ => {r : ℝ | ∀ᶠ n in atTop,f n≤r}
  have low (f : ℕ → ℝ) (h : ∀ n,0≤f n) : BddBelow (U f) := by
    refine ⟨0,fun r hr => ?_⟩
    obtain ⟨n,m⟩ := (show ∀ᶠ n in atTop,f n≤r from hr).exists
    exact (h n).trans m
  have shift (f g : ℕ → ℝ) (h : ∀ᶠ n in atTop,|f n-g n|≤e n)
      {r : ℝ} (hr : r ∈ U f) {u : ℝ} (k : 0<u) : r+u ∈ U g := by
    filter_upwards [h,t.eventually_lt_const k,show ∀ᶠ n in atTop,f n≤r from hr] with n j v w
    linarith [(abs_le.mp j).1]
  have rev : ∀ᶠ n in atTop,|y n-x n|≤e n := d.mono fun n h => by rwa [abs_sub_comm]
  have le (f g : ℕ → ℝ) (h : ∀ᶠ n in atTop,|f n-g n|≤e n)
      (c : (U f).Nonempty) (k : BddBelow (U g)) : sInf (U g)≤sInf (U f) := by
    refine le_csInf c fun r hr => le_of_forall_pos_le_add fun u hu => ?_
    exact csInf_le k (shift f g h hr hu)
  rw [limsup_eq,limsup_eq]
  change sInf (U x)=sInf (U y)
  by_cases h : (U x).Nonempty
  · have j : (U y).Nonempty := ⟨_,shift x y d h.choose_spec one_pos⟩
    exact le_antisymm (le y x rev j (low x a)) (le x y d h (low y b))
  · have j : ¬(U y).Nonempty := fun v => h ⟨_,shift y x rev v.choose_spec one_pos⟩
    rw [Set.not_nonempty_iff_eq_empty.mp h,Set.not_nonempty_iff_eq_empty.mp j]

end
end SlabHeat3D.EulerSum
