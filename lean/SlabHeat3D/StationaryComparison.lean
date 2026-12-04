import SlabHeat3D.FrozenIntegral
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

def comparisonCost (r M D A B : ℝ) := 8*M*(2*A+2*r*B)+2*(B+4*M*(A*D))

/-- On the original normal coordinate, keep the exact critical value and
curvature. The complex amplitude needs only one derivative. No mixed
derivative of the amplitude or differentiation of an inverse chart occurs. -/
theorem stationary_comparison {t r M D A B : ℝ} {f : ℝ → ℝ} {w : ℝ → ℂ}
    (ht : 0<t) (hr : 0≤r) (hm : 0<M) (hd : 0≤D) (ha : 0≤A) (hb : 0≤B)
    (h : StationaryLine f r M D) (a : LineAmplitude w r A B) :
    ‖(∫ x in (-r)..r, osc t f x*w x)-
      (∫ x in (-r)..r, osc t (parabola (deriv (deriv f) 0)) x)*(osc t f 0*w 0)‖≤
      comparisonCost r M D A B*t^(-((2:ℝ)/3)) := by
  let d := coreRadius t
  let K := 4*(M*d^2)*(2*A+2*r*B)
  let L := (B+4*M*(A*D))*d^2
  have pd : 0<d := (core_scale ht).1
  have pk : 0≤K := by unfold K; positivity
  have z : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr,hr⟩
  have cont : ContinuousOn (frozenError t f w) (Icc (-r) r) :=
    ((osc_cont h.smooth t).mul (fun x hx => (a.smooth x hx).continuousAt.continuousWithinAt)).sub
      ((osc_cont (fun x _ => parabola_smooth _ x) t).mul continuousOn_const)
  have middle (l u v : ℝ) (le : l≤u) (side : (l=0 ∧ u=v) ∨ (l=v ∧ u=0))
      (len : u-l≤d) (sub : Icc l u ⊆ Icc (-r) r) :
      ‖∫ x in l..u, frozenError t f w x‖≤L := by
    simp only [frozen_factor]
    exact anchored_half le side len ht hm (h.second 0 z) hb (mul_nonneg ha hd)
      (frozen_zero t f w) (fun x hx => (frozen_weight_bound ht ha h a x (sub hx)).1)
      (fun x hx => (frozen_weight_bound ht ha h a x (sub hx)).2)
  have b : ‖∫ x in (-r)..r, frozenError t f w x‖≤2*K+2*L := by
    rcases le_total d r with k|k
    · exact four_intervals pd k cont (fun _ _ => frozen_tail ht hr hm hb h a) middle
    have i : ContinuousOn (frozenError t f w) [[-r,0]] := by
      rw [uIcc_of_le z.1]
      exact cont.mono (Icc_subset_Icc le_rfl hr)
    have j : ContinuousOn (frozenError t f w) [[0,r]] := by
      rw [uIcc_of_le hr]
      exact cont.mono (Icc_subset_Icc z.1 le_rfl)
    rw [←intervalIntegral.integral_add_adjacent_intervals i.intervalIntegrable j.intervalIntegrable]
    apply (norm_add_le _ _).trans
    have x := middle (-r) 0 (-r) z.1 (Or.inr ⟨rfl,rfl⟩) (by linarith) (Icc_subset_Icc le_rfl hr)
    have y := middle 0 r r hr (Or.inl ⟨rfl,rfl⟩) (by linarith) (Icc_subset_Icc z.1 le_rfl)
    linarith only [x,y,pk]
  rw [←frozen_integral_identity h a (z.1.trans hr) (Subset.refl _),←(core_scale ht).2.1]
  exact b.trans (le_of_eq (by unfold K L d comparisonCost; ring))

end Dispersion

end
end SlabHeat3D
