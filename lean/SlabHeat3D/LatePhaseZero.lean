import SlabHeat3D.BeforeFrequencyIntegration
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate

open Filter
/-- Frequency cancellation supplied by the supports in R11 (88)
and R13 after (111). The time s is microscopic, so the frequency
is η/N. The absolute integrability is part of every assertion. -/
structure LatePhaseZero (b : ℝ → ℂ) (N T : ℝ) (f : ℝ → ℂ) : Prop where
  integrable : Integrable (fun η => b η*f η)
  zero : ∀ s,T≤s → (∫ η : ℝ,portPhase (η/N) s*(b η*f η))=0

variable {b f : ℝ → ℂ} {N T : ℝ}

theorem phase_shift (ξ s t : ℝ) :
    portPhase ξ (s+t)=portPhase ξ s*portPhase ξ t := by
  unfold portPhase
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_integrable {u : ℝ → ℂ} (hu : Integrable u) (N s : ℝ) :
    Integrable (fun η => portPhase (η/N) s*u η) := by
  have c : Continuous (fun η => portPhase (η/N) s) := by unfold portPhase; fun_prop
  refine hu.norm.mono' (c.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  exact ae_of_all _ fun η => by rw [norm_mul,port_phase_unit,one_mul]

theorem LatePhaseZero.scale (h : LatePhaseZero b N T f) (z : ℂ) :
    LatePhaseZero b N T (fun η => z*f η) := by
  constructor
  · simp only [mul_left_comm _ z]
    exact h.integrable.const_mul z
  · intro s hs
    simp only [mul_left_comm _ z,integral_const_mul,h.zero s hs,mul_zero]

theorem late_phase_sum {ι : Type*} (p : Finset ι) (u : ι → ℝ → ℂ)
    (h : ∀ i ∈ p,LatePhaseZero b N T (u i)) :
    LatePhaseZero b N T (fun η => ∑ i ∈ p,u i η) := by
  constructor
  · simp only [mul_sum]
    exact integrable_finset_sum _ fun i hi => (h i hi).integrable
  · intro s hs
    simp only [mul_sum]
    rw [integral_finset_sum _ (fun i hi => phase_integrable (h i hi).integrable N s)]
    exact sum_eq_zero fun i hi => (h i hi).zero s hs

/-- One time integral adds only a nonnegative delay. Absolute
integrability is paid before interchanging the two integrations. -/
theorem LatePhaseZero.delay (h : LatePhaseZero b N T f)
    {m : Measure ℝ} [SFinite m] (pos : ∀ᵐ t ∂m,0≤t)
    {w : ℝ → ℂ} (hw : Integrable w m) :
    LatePhaseZero b N T (fun η => (∫ t,portPhase (η/N) t*w t ∂m)*f η) := by
  let u := fun η t => portPhase (η/N) t*w t*(b η*f η)
  have cont : Continuous (fun p : ℝ × ℝ => portPhase (p.1/N) p.2) := by
    unfold portPhase; fun_prop
  have i : Integrable (Function.uncurry u) (volume.prod m) := by
    have a := h.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν:=m))
    have d := hw.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ:=(volume : Measure ℝ)))
    refine (h.integrable.norm.mul_prod hw.norm).mono'
      ((cont.aestronglyMeasurable.mul d).mul a) ?_
    filter_upwards with p
    change ‖portPhase (p.1/N) p.2*w p.2*(b p.1*f p.1)‖≤‖b p.1*f p.1‖*‖w p.2‖
    rw [norm_mul,norm_mul,port_phase_unit,one_mul,mul_comm]
  have eq (η) : b η*((∫ t,portPhase (η/N) t*w t ∂m)*f η)=∫ t,u η t ∂m := by
    unfold u
    rw [integral_mul_const]; ring
  constructor
  · simp_rw [eq]
    exact i.integral_prod_left
  · intro s hs
    let v := fun η t => portPhase (η/N) s*u η t
    have j : Integrable (Function.uncurry v) (volume.prod m) := by
      have c : Continuous (fun p : ℝ × ℝ => portPhase (p.1/N) s) := by
        unfold portPhase; fun_prop
      refine i.norm.mono' (c.aestronglyMeasurable.mul i.aestronglyMeasurable) ?_
      filter_upwards with p
      change ‖portPhase (p.1/N) s*u p.1 p.2‖≤‖u p.1 p.2‖
      rw [norm_mul,port_phase_unit,one_mul]
    simp_rw [eq,←integral_const_mul]
    rw [integral_integral_swap (f:=v) j]
    apply integral_eq_zero_of_ae
    filter_upwards [pos] with t ht
    have e (η) : v η t=w t*(portPhase (η/N) (s+t)*(b η*f η)) := by
      unfold v u
      rw [phase_shift]; ring
    simp_rw [e,integral_const_mul,h.zero (s+t) (by linarith),mul_zero]
    rfl

end
end SlabHeat3D
