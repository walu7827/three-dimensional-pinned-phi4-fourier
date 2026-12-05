import SlabHeat3D.PhaseAverage
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open scoped FourierTransform Interval
open Real (sinc)

/-- Integrate the actual inner difference. Both separate integrals
exist, so the estimate applies to their difference as written in R5. -/
theorem frequency_error {δ n t T A D H : ℝ} (hd : 0<δ) (hn : 0<n) (ht : δ*n≤t)
    (hT : 1≤T) (p : 0≤H) {f g : ℝ → ℂ} (mf : Measurable f) (mg : Measurable g)
    (a : ∀ l,‖f l‖≤A) (d : ∀ l,‖f l-g l‖≤D+H*phasePenalty t T l) :
    Integrable f (recordFrequency 1) ∧ Integrable g (recordFrequency 1) ∧
    ‖∫ l,f l ∂recordFrequency 1‖≤A ∧
    ‖(∫ l,f l ∂recordFrequency 1)-(∫ l,g l ∂recordFrequency 1)‖≤
      D+H*((20/δ+40)*(T/n*Real.log (2+n))) := by
  letI := record_probability zero_lt_one
  have ca : Integrable (fun _ => A) (recordFrequency 1) := integrable_const _
  have cd : Integrable (fun _ => D) (recordFrequency 1) := integrable_const _
  have b := (phase_penalty_integrable t (zero_le_one.trans hT)).const_mul H
  have i := ca.mono' mf.aestronglyMeasurable (ae_of_all _ a)
  have k : Integrable (fun l => f l-g l) (recordFrequency 1) :=
    (cd.add b).mono' (mf.sub mg).aestronglyMeasurable (ae_of_all _ d)
  have j : Integrable g (recordFrequency 1) := by
    have v : Integrable (fun l => f l-(f l-g l)) (recordFrequency 1) := i.sub k
    simpa only [sub_sub_cancel] using v
  refine ⟨i,j,?_,?_⟩
  · simpa using norm_integral_le_of_norm_le ca (ae_of_all _ a)
  · rw [←integral_sub i j]
    refine (norm_integral_le_of_norm_le (cd.add b) (ae_of_all _ d)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add cd b,integral_const_mul]
    simp only [integral_const,probReal_univ,one_smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (phase_average hd hn ht hT) p)

end
end SlabHeat3D
