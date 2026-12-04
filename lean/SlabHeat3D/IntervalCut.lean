import SlabHeat3D.IntervalParts
import SlabHeat3D.DerivativeCut
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

/-- Two clipped tails and one central interval. If clipping collapses
a tail to a point, no derivative condition is imposed there. -/
theorem clipped_tails {a b c d K : ℝ} (hc : c ∈ Icc a b) (hd : 0<d) (hk : 0≤K)
    {w : ℝ → ℂ} (hw : ContinuousOn w (Icc a b)) (unit : ∀ x, ‖w x‖=1)
    (tail : ∀ l r : ℝ, l≤r → Icc l r ⊆ Icc a b →
      (∀ x ∈ Icc l r, 2*d≤|x-c|) → ‖∫ x in l..r, w x‖≤K) :
    ‖∫ x in a..b, w x‖≤2*K+4*d := by
  let u := max a (c-2*d)
  let v := min b (c+2*d)
  have au : a≤u := le_max_left _ _
  have uc : u≤c := max_le hc.1 (by linarith)
  have cv : c≤v := le_min hc.2 (by linarith)
  have vb : v≤b := min_le_left _ _
  have uv := uc.trans cv
  have left : ‖∫ x in a..u, w x‖≤K := by
    rcases le_total (c-2*d) a with h|h
    · simpa [u,max_eq_left h] using hk
    · apply tail _ _ au (Icc_subset_Icc le_rfl (uv.trans vb))
      intro x hx
      have e : x≤c-2*d := (max_eq_right h : u=c-2*d) ▸ hx.2
      exact le_trans (by linarith : 2*d≤ -(x-c)) (neg_le_abs _)
  have right : ‖∫ x in v..b, w x‖≤K := by
    rcases le_total b (c+2*d) with h|h
    · simpa [v,min_eq_left h] using hk
    · apply tail _ _ vb (Icc_subset_Icc (au.trans uv) le_rfl)
      intro x hx
      have e : c+2*d≤x := (min_eq_right h : v=c+2*d) ▸ hx.1
      exact le_trans (by linarith : 2*d≤x-c) (le_abs_self _)
  have middle : ‖∫ x in u..v, w x‖≤4*d := by
    have q := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v)
      (f := w) (C := 1) (fun x _ => (unit x).le)
    rw [abs_of_nonneg (sub_nonneg.mpr uv)] at q
    linarith only [q,show c-2*d≤u from le_max_right _ _,show v≤c+2*d from min_le_right _ _]
  have int {x y : ℝ} (l : x≤y) (m : a≤x) (n : y≤b) : IntervalIntegrable w volume x y :=
    (show ContinuousOn w [[x,y]] by rw [uIcc_of_le l]; exact hw.mono (Icc_subset_Icc m n)).intervalIntegrable
  rw [←intervalIntegral.integral_add_adjacent_intervals (int (au.trans uv) le_rfl vb)
    (int vb (au.trans uv) le_rfl),
    ←intervalIntegral.integral_add_adjacent_intervals (int au le_rfl (uv.trans vb)) (int uv au vb)]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add left middle)) right).trans (by linarith))

end Dispersion

end
end SlabHeat3D
