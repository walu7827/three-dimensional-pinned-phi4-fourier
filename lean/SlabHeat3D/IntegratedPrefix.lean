import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace SlabHeat3D
open MeasureTheory Set Function
noncomputable section

/-- The area under the time primitive equals the triangular integral. -/
theorem integrated_prefix_triangle {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ u, ‖f u‖≤C)
    {T : ℝ} (hT : 0≤T) :
    (∫ r in (0:ℝ)..T, ∫ u in (0:ℝ)..r, f u)=∫ u in (0:ℝ)..T,(T-u)*f u := by
  let G := fun r : ℝ => ∫ u in (0:ℝ)..r, f u
  let L := (volume : Measure ℝ).restrict (Ioc 0 T)
  letI : IsFiniteMeasure L := by dsimp [L]; infer_instance
  let Z := fun r a : ℝ => if a ≤ r then f a else 0
  have hz : Measurable (uncurry Z) :=
    (hf.comp measurable_snd).ite (measurableSet_le measurable_snd measurable_fst) measurable_const
  have iz : Integrable (uncurry Z) (L.prod L) := by
    apply Integrable.mono' (integrable_const C) hz.aestronglyMeasurable
    apply ae_of_all; intro p; dsimp [Z,uncurry]; split
    · exact hC _
    · simpa using (norm_nonneg (f 0)).trans (hC 0)
  have aem : ∀ᵐ r ∂L, r ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  have left : (∫ r, G r ∂L) = ∫ r, ∫ a, Z r a ∂L ∂L := by
    apply integral_congr_ae
    filter_upwards [aem] with r hr
    change (∫ a in (0:ℝ)..r, f a) = ∫ a, (Iic r).indicator f a ∂L
    rw [intervalIntegral.integral_of_le hr.1.le,integral_indicator measurableSet_Iic]
    have E : Iic r ∩ Ioc 0 T = Ioc 0 r := by ext x; simp only [mem_inter_iff,mem_Iic,mem_Ioc]; exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hr.2⟩⟩
    simp only [L,Measure.restrict_restrict measurableSet_Iic,E]
  have right : (∫ a, ∫ r, Z r a ∂L ∂L) = ∫ a, (T-a)*f a ∂L := by
    apply integral_congr_ae
    filter_upwards [aem] with a ha
    change (∫ r, (Ici a).indicator (fun _ => f a) r ∂L) = _
    rw [integral_indicator measurableSet_Ici]
    have E : Ici a ∩ Ioc 0 T = Icc a T := by ext x; simp only [mem_inter_iff,mem_Ici,mem_Ioc,mem_Icc]; exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ha.1.trans_le h.1,h.2⟩⟩
    simp only [L,Measure.restrict_restrict measurableSet_Ici,E,setIntegral_const,Real.volume_real_Icc_of_le ha.2,smul_eq_mul]
  simp only [intervalIntegral.integral_of_le hT]
  exact left.trans ((integral_integral_swap iz).trans right)

end
end SlabHeat3D
