import SlabHeat3D.RecordFourier
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open scoped FourierTransform Interval
open Real (sinc)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem phase_times_integrable {f : X → ℂ} (hf : Integrable f μ)
    {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Integrable (fun x => portPhase (a x) (b x)*f x) μ := by
  have m : Measurable (fun x => portPhase (a x) (b x)) := by
    unfold portPhase
    fun_prop
  exact hf.norm.mono' (m.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x => by simp only [norm_mul,port_phase_unit,one_mul,le_refl])

/-- Exchange the single frequency of (17) with all three times.
Absolute integrability is preserved because the multiplier has norm one. -/
theorem tent_exchange [SFinite μ] {t : ℝ} (ht : 0<t) {s : X → ℝ} (hs : Measurable s)
    {f : X → ℂ} (hf : Integrable f μ) :
    Integrable (fun x => (recordTent t (s x):ℂ)*f x) μ ∧
    (∫ x,(recordTent t (s x):ℂ)*f x ∂μ)=
      ∫ l,(∫ x,portPhase (l/t) (s x)*f x ∂μ) ∂recordFrequency 1 := by
  letI := record_probability zero_lt_one
  have j : Integrable (fun z : X × ℝ => portPhase (z.2/t) (s z.1)*f z.1)
      (μ.prod (recordFrequency 1)) := by
    have a := hf.mul_prod (integrable_const (μ:=recordFrequency 1) (1:ℂ))
    simp only [mul_one] at a
    exact phase_times_integrable a (measurable_snd.div_const t) (hs.comp measurable_fst)
  have e (x) : (∫ l,portPhase (l/t) (s x)*f x ∂recordFrequency 1)=
      (recordTent t (s x):ℂ)*f x := by rw [integral_mul_const,record_fourier_unit ht]
  have i := j.integral_prod_left
  have k := integral_integral_swap
    (f:=fun x l => portPhase (l/t) (s x)*f x) j
  simp_rw [e] at k
  exact ⟨by simpa only [e] using i,k⟩

end
end SlabHeat3D
