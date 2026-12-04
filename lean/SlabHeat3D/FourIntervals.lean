import SlabHeat3D.AnchoredParts
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

theorem four_intervals {r d K L : ℝ} (hd : 0<d) (hr : d≤r) {w : ℝ → ℂ}
    (hw : ContinuousOn w (Icc (-r) r))
    (tail : ∀ a b : ℝ, a≤b → Icc a b ⊆ Icc (-r) r → (∀ x ∈ Icc a b, d≤|x|) →
      ‖∫ x in a..b, w x‖≤K)
    (middle : ∀ a b z : ℝ, a≤b → ((a=0 ∧ b=z) ∨ (a=z ∧ b=0)) → b-a≤d →
      Icc a b ⊆ Icc (-r) r → ‖∫ x in a..b, w x‖≤L) :
    ‖∫ x in (-r)..r, w x‖≤2*K+2*L := by
  have left := tail (-r) (-d) (by linarith) (Icc_subset_Icc le_rfl (by linarith))
    (fun x hx => (show d≤ -x by linarith [hx.2]).trans (neg_le_abs _))
  have right := tail d r hr (Icc_subset_Icc (by linarith) le_rfl)
    (fun x hx => hx.1.trans (le_abs_self _))
  have l := middle (-d) 0 (-d) (by linarith) (Or.inr ⟨rfl,rfl⟩) (by linarith)
    (Icc_subset_Icc (by linarith) (by linarith))
  have u := middle 0 d d hd.le (Or.inl ⟨rfl,rfl⟩) (by linarith)
    (Icc_subset_Icc (by linarith) hr)
  have add (a b c : ℝ) (ha : -r≤a) (hab : a≤b) (hbc : b≤c) (hc : c≤r) :
      ‖∫ x in a..c, w x‖≤‖∫ x in a..b, w x‖+‖∫ x in b..c, w x‖ := by
    have i : ContinuousOn w [[a,b]] := by
      rw [uIcc_of_le hab]
      exact hw.mono (Icc_subset_Icc ha (hbc.trans hc))
    have j : ContinuousOn w [[b,c]] := by
      rw [uIcc_of_le hbc]
      exact hw.mono (Icc_subset_Icc (ha.trans hab) hc)
    rw [←intervalIntegral.integral_add_adjacent_intervals i.intervalIntegrable j.intervalIntegrable]
    exact norm_add_le _ _
  have p := add (-r) 0 r le_rfl (by linarith) (by linarith) le_rfl
  have q := add (-r) (-d) 0 le_rfl (by linarith) (by linarith) (by linarith)
  have v := add 0 d r (by linarith) hd.le hr le_rfl
  linarith only [p,q,v,left,right,l,u]

end Dispersion

end
end SlabHeat3D
