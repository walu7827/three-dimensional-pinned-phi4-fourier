import SlabHeat3D.FaceExtension
import SlabHeat3D.FaceRampParts
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform

/-- The interval length and the smooth cutoff derivatives are bounded
on one fixed rectangle, independently of the angular frequency. -/
theorem face_ramp_bound {δ L : ℝ} (hd : 0<δ) (j : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ η h : ℝ,h ∈ Icc δ L →
      ‖faceOsc η (-3) h (iteratedDeriv j (faceRamp h))‖≤C := by
  obtain ⟨D,b⟩ := ((isCompact_Icc (a:=δ) (b:=L)).prod
    (isCompact_Icc (a:=-3) (b:=L))).exists_bound_of_continuousOn (face_ramp_joint j).continuousOn
  refine ⟨|D| * |L-(-3)|,by positivity,?_⟩
  intro η h hh
  have l : -3≤h := by linarith [hh.1]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=|D|) ?_).trans
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  · intro x hx
    rw [uIoc_of_le l] at hx
    rw [norm_mul,port_phase_unit,one_mul]
    exact (b (h,x) ⟨hh,hx.1.le,hx.2.trans hh.2⟩).trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonneg (sub_nonneg.mpr (l.trans hh.2))]
    linarith [hh.2]

theorem face_knot_bound {a A h : ℝ} (ha : 0≤a) (hu : a≤A) (hh : 0≤h) :
    ‖faceKnot a h‖≤A^2 := by
  rw [faceKnot,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hh))).trans (by gcongr)

theorem face_smooth_bound {δ L : ℝ} (hd : 0<δ) (hl : δ≤L) (A : ℝ) (j : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ a : ℝ,0≤a → a≤A → ∀ η : ℝ,
      ‖∫ h in δ..L,faceKnot a h*faceOsc η (-3) h (iteratedDeriv j (faceRamp h))‖≤C := by
  obtain ⟨D,p,b⟩ := face_ramp_bound (L:=L) hd j
  refine ⟨A^2*D*|L-δ|,by positivity,?_⟩
  intro a ha hu η
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro h hh
  rw [uIoc_of_le hl] at hh
  rw [norm_mul]
  exact mul_le_mul (face_knot_bound ha hu (hd.le.trans hh.1.le)) (b η h ⟨hh.1.le,hh.2⟩)
    (norm_nonneg _) (sq_nonneg _)

end
end SlabHeat3D
