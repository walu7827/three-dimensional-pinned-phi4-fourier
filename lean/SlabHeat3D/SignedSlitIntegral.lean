import SlabHeat3D.HalfStripIntegral
import SlabHeat3D.VerticalPoleMass
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
namespace SlabHeat3D
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem truncated_regular_line {F : ℂ → ℂ} {x : ℝ} (hx : x≠0)
    (hi : Integrable (fun y => F (verticalPoint x y)/verticalPoint x y)) (T : ℝ) :
    (∫ y in -T..T,dslope F 0 (verticalPoint x y))=
      (∫ y in -T..T,F (verticalPoint x y)/verticalPoint x y)-
        F 0*(∫ y in -T..T,1/verticalPoint x y) := by
  have c := continuous_const (y:=(1:ℂ)) |>.div (continuous_vertical_point x) (vertical_ne_of_re hx)
  have eq (y : ℝ) : dslope F 0 (verticalPoint x y)=
      F (verticalPoint x y)/verticalPoint x y-F 0*(1/verticalPoint x y) := by
    rw [regular_slope_eq F (vertical_ne_of_re hx y)]; ring
  simp_rw [eq]
  have q : Continuous (fun y => F 0*(1/verticalPoint x y)) := continuous_const.mul c
  rw [intervalIntegral.integral_sub hi.intervalIntegrable (q.intervalIntegrable _ _),intervalIntegral.integral_const_mul]

theorem abs_le_bank_width {x u : ℝ} (hu : u∈uIcc 0 x) : |u|≤|x| := by
  rcases mem_uIcc.mp hu with h|h
  · exact (abs_of_nonneg h.1).trans_le (h.2.trans (le_abs_self _))
  rw [abs_of_nonpos h.2]; exact (neg_le_neg h.1).trans (neg_le_abs _)

/-- Upward integration on both outer lines. The difference has the
right-minus-left jump and the positive residue of F(z)/z at zero. -/
theorem signed_slit_integral {η : ℝ} (hp : 0<η) (F : ℂ → ℂ) (R L : ℝ → ℂ)
    (d0 : DifferentiableAt ℂ F 0)
    (hol : ∀ z : ℂ,|z.re|≤η → z.re≠0 → DifferentiableAt ℂ F z)
    (right : ∀ y,Tendsto F (𝓝[openBank η] (verticalPoint 0 y)) (𝓝 (R y)))
    (left : ∀ y,Tendsto F (𝓝[openBank (-η)] (verticalPoint 0 y)) (𝓝 (L y)))
    (high : ∀ δ : ℝ,0<δ → ∃ Y : ℝ,∀ y,Y≤|y| →
      R y=F (verticalPoint 0 y) ∧ L y=F (verticalPoint 0 y) ∧
      ∀ u : ℝ,|u|≤η → ‖dslope F 0 (verticalPoint u y)‖≤δ)
    (inte : ∀ x : ℝ,|x|=η → Integrable (fun y => F (verticalPoint x y)/verticalPoint x y)) :
    let jump := fun y => (R y-L y)/verticalPoint 0 y
    Continuous jump ∧ Integrable jump ∧
    (∫ y : ℝ,F (verticalPoint η y)/verticalPoint η y)-
    (∫ y : ℝ,F (verticalPoint (-η) y)/verticalPoint (-η) y)=
      (∫ y : ℝ,jump y)+F 0*((2*Real.pi:ℝ):ℂ) := by
  intro jump
  have pr : |η|=η := abs_of_pos hp
  have pl : |-η|=η := by rw [abs_neg,pr]
  obtain ⟨cr,tr⟩ := half_strip_integral hp.ne' d0
    (fun z hz => hol z ((abs_le_bank_width hz).trans_eq pr)) right (by
      intro δ dp; obtain ⟨Y,h⟩ := high δ dp
      exact ⟨Y,fun y hy => ⟨(h y hy).1,fun _ hu => (h y hy).2.2 _ ((abs_le_bank_width hu).trans_eq pr)⟩⟩)
  obtain ⟨cl,tl⟩ := half_strip_integral (neg_ne_zero.mpr hp.ne') d0
    (fun z hz => hol z ((abs_le_bank_width hz).trans_eq pl)) left (by
      intro δ dp; obtain ⟨Y,h⟩ := high δ dp
      exact ⟨Y,fun y hy => ⟨(h y hy).2.1,fun _ hu => (h y hy).2.2 _ ((abs_le_bank_width hu).trans_eq pl)⟩⟩)
  have diff : jump=fun y => bankSlope F R y-bankSlope F L y := by
    funext y; by_cases hy : y=0
    · subst y; simp [jump,bankSlope,show verticalPoint 0 0=0 from rfl]
    simp only [jump,bankSlope,if_neg hy]; ring
  have cj : Continuous jump := diff.symm ▸ cr.sub cl
  obtain ⟨Y,b⟩ := high 1 zero_lt_one
  have supp : Function.support jump ⊆ Icc (-Y) Y := by
    intro y hy
    have lt : |y|<Y := by
      by_contra! h
      exact hy (by simp [jump,(b y h).1,(b y h).2.1])
    exact abs_le.mp lt.le
  have ij : Integrable jump := cj.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc supp)
  refine ⟨cj,ij,?_⟩
  have ir := inte η pr
  have il := inte (-η) pl
  have v := ((intervalIntegral_tendsto_integral ir tendsto_neg_atTop_atBot tendsto_id).sub
    (intervalIntegral_tendsto_integral il tendsto_neg_atTop_atBot tendsto_id)).sub
    ((intervalIntegral_tendsto_integral ij tendsto_neg_atTop_atBot tendsto_id).add
      ((vertical_pole_mass hp).const_mul (F 0)))
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique v
  have h := tr.sub tl
  rw [sub_zero] at h
  apply h.congr'; apply Eventually.of_forall; intro T
  have p (x : ℝ) (hx : x≠0) : IntervalIntegrable (fun y => (1:ℂ)/verticalPoint x y) volume (-T) T :=
    (continuous_const.div (continuous_vertical_point x) (vertical_ne_of_re hx)).intervalIntegrable _ _
  simp only [id_eq]
  rw [truncated_regular_line hp.ne' ir,truncated_regular_line (neg_ne_zero.mpr hp.ne') il,
    diff,intervalIntegral.integral_sub (cr.intervalIntegrable ..) (cl.intervalIntegrable ..),
    intervalIntegral.integral_sub (p η hp.ne') (p (-η) (neg_ne_zero.mpr hp.ne'))]
  ring

end
end SlabHeat3D
