import SlabHeat3D.MarkedTimeScale
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set
open scoped Interval
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

/-- The quantity A of R21 §3. The phase may be included in w. -/
def markIntegral (R : ℝ) (w : ℝ → ℂ) :=
  ∫ t in Icc (0:ℝ) R,‖w t‖*markDecay t

theorem mark_decay_cont (R : ℝ) : ContinuousOn markDecay (Icc 0 R) := by
  apply (continuous_const.add continuous_id).continuousOn.rpow continuousOn_const
  intro t ht
  exact Or.inl (show (1:ℝ)+t≠0 by linarith [ht.1])

theorem mark_integrable {w : ℝ → ℂ} (hw : MemLp w 2 μ) :
    Integrable (fun t => ‖w t‖*markDecay t) μ :=
  IntegrableOn.mul_continuousOn (hw.integrable (by norm_num)).norm
    (mark_decay_cont R) isCompact_Icc

theorem mark_integral_nonneg (R : ℝ) (w : ℝ → ℂ) : 0≤markIntegral R w := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact mul_nonneg (norm_nonneg _) (mark_decay_pos ht.1).le

theorem mark_decay_integral (hr : 0≤R) : (∫ t in Icc (0:ℝ) R,markDecay t)≤13 := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hr]
  unfold markDecay
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x^(-((14:ℝ)/13))) 1]
  rw [integral_rpow (Or.inr ⟨by norm_num,by
    rw [uIcc_of_le (by linarith : 1+(0:ℝ)≤1+R)]
    intro h; linarith only [h.1]⟩)]
  norm_num
  have h : 0≤(1+R)^(-((1:ℝ)/13)) := by positivity
  linarith

theorem mark_integral_le (hr : 0≤R) {w : ℝ → ℂ} (hw : MemLp w 2 μ)
    (unit : ∀ᵐ t ∂μ,‖w t‖≤1) : markIntegral R w≤13 := by
  apply le_trans _ (mark_decay_integral hr)
  apply integral_mono_ae (mark_integrable hw)
    ((mark_decay_cont R).integrableOn_compact isCompact_Icc)
  filter_upwards [unit,ae_restrict_mem measurableSet_Icc] with t h ht
  exact mul_le_of_le_one_left (mark_decay_pos ht.1).le h
end
end SlabHeat3D
