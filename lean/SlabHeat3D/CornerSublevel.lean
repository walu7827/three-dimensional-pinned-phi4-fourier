import SlabHeat3D.GradientArea
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set
open scoped ENNReal

def coreRadius (t : ℝ) := t^(-((1:ℝ)/3))

theorem core_scale {t : ℝ} (ht : 0<t) :
    0<coreRadius t ∧ (coreRadius t)^2=t^(-((2:ℝ)/3)) ∧
      1/(t*coreRadius t)=t^(-((2:ℝ)/3)) := by
  unfold coreRadius
  refine ⟨by positivity,?_,?_⟩
  · rw [pow_two,←Real.rpow_add ht]
    norm_num
  · rw [show t*t^(-((1:ℝ)/3))=t^((2:ℝ)/3) by
          rw [show (2:ℝ)/3=1+ -(1/3) by norm_num,Real.rpow_add ht,Real.rpow_one],
        one_div,Real.rpow_neg ht.le]

/-- The entire central square is allowed, independently of its gradient.
Outside it the bound uses the actual normalized planar gradient. -/
def SlowZone (f : PlanePoint → ℝ) (s : ℝ) (c : Control → Direction)
    (b : Control) (δ : ℝ) (u : Control) (w : Direction) (t L : ℝ) : Set Direction :=
  {x | dist (u,x) (b,0)<δ ∧
    (‖x-c u‖≤coreRadius t ∨
     (4*|meanCurv f s (u,c u)|≤‖x-c u‖ ∧
      t*‖planeGrad f s u x-w‖^2≤L*‖x-c u‖))}

theorem slow_area {f : PlanePoint → ℝ} {s : ℝ} {b : Control} {c : Control → Direction}
    (h : CubicAt f (b,0) s⁻¹) (hn : s≠0) (hc : Centered f s b c) :
    ∃ δ K : ℝ, 0<δ ∧ 0<K ∧ ∀ (u : Control) (w : Direction) (t L : ℝ), 0<t → 0≤L →
      volume (SlowZone f s c b δ u w t L) ≤
        ENNReal.ofReal (K*(1+L)*t^(-((2:ℝ)/3))) := by
  obtain ⟨δ,hδ,sep⟩ := Metric.eventually_nhds_iff.mp (gradient_separation h hn hc)
  obtain ⟨K,hk,tail⟩ := gradient_tail_area
  refine ⟨δ,4+K,hδ,by positivity,?_⟩
  intro u w t L ht hl
  obtain ⟨hr,sq,inv⟩ := core_scale ht
  let S := SlowZone f s c b δ u w t L
  let B := Metric.closedBall (c u) (coreRadius t)
  have outer (x) (hx : x ∈ S \ B) :
      coreRadius t<‖x-c u‖ ∧ 4*|meanCurv f s (u,c u)|≤‖x-c u‖ ∧
      t*‖planeGrad f s u x-w‖^2≤L*‖x-c u‖ := by
    have l : coreRadius t<‖x-c u‖ := by
      simpa [B,Metric.mem_closedBall,dist_eq_norm] using hx.2
    exact ⟨l,hx.1.2.resolve_left l.not_ge⟩
  have bound := tail (planeGrad f s u) (c u) w (S \ B) (coreRadius t) t L hr ht hl
    (fun x hx => sep (y := (u,x)) hx.1.1 (outer x hx).2.1)
    (fun x hx => ⟨(outer x hx).1.le,(outer x hx).2.2⟩)
  have cover : S ⊆ B ∪ (S \ B) := fun x hx => by
    by_cases k : x ∈ B
    · exact Or.inl k
    · exact Or.inr ⟨hx,k⟩
  apply ((measure_mono cover).trans (measure_union_le _ _)).trans
  apply (add_le_add (le_refl _) bound).trans
  unfold B
  rw [square_volume _ hr.le,←ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow,sq,show K*L/(t*coreRadius t)=K*L*(1/(t*coreRadius t)) by ring,inv]
  have p : 0<t^(-((2:ℝ)/3)) := by positivity
  nlinarith only [mul_nonneg hk p.le,mul_nonneg hl p.le]

end Dispersion

end
end SlabHeat3D
