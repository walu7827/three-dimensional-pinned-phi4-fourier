import SlabHeat3D.SourceFourierMeasure
import SlabHeat3D.SourceTimeTest
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ℓ B : ℝ}
/-- Both inputs in R13 use the sum a + b/ℓ. Keep the original
angular frequency and an arbitrary integrable density, including b_n. -/
theorem response_time_kernel (hl : 0<ℓ) {a : ℝ} (ha : 0≤a)
    {β k : ℝ → ℂ} (i : Integrable β)
    (inv : ∀ t,0≤t → (∫ η,β η*portPhase η t)=k t)
    {v : ℝ → ℂ} (c : Continuous v) :
    let y := fun η => β η*portPhase η a*(∫ b in Ioc 0 (ℓ*B),portPhase (η/ℓ) b*v b)
    Integrable y ∧ IntegrableOn (fun b => k (a+b/ℓ)*v b) (Ioc 0 (ℓ*B)) ∧
      (∫ η,y η)=∫ b in Ioc 0 (ℓ*B),k (a+b/ℓ)*v b := by
  intro y
  have pos : ∀ᵐ b ∂volume.restrict (Ioc 0 (ℓ*B)),0≤a+b/ℓ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with b h
    exact add_nonneg ha (div_nonneg h.1.le hl.le)
  have p (t) (h : 0≤t) : (∫ η,β η*portPhase (η/1) t)=k t := by
    simpa using inv t h
  obtain ⟨j,l,e⟩ := source_fourier_measure i 1 p
    (measurable_const.add (measurable_id'.div_const ℓ)) pos c.integrableOn_Ioc
  have t (η b : ℝ) : portPhase (η/1) (a+b/ℓ)=portPhase η a*portPhase (η/ℓ) b := by
    rw [div_one,source_phase_sum]
    unfold portPhase
    rw [show η*(b/ℓ)=η/ℓ*b by ring]
  simp only [t,mul_assoc,integral_const_mul] at l e
  simpa only [y,mul_assoc] using And.intro l (And.intro j e.symm)

/-- Integration by parts in R13 (116) at fixed propagation time.
The upper endpoint vanishes by support, the lower by the primitive. -/
theorem response_test_parts (hl : 0<ℓ) (hb : 0≤B) {a : ℝ} (ha : 0≤a)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B))
    {v : ℝ → ℂ} (c : Continuous v) :
    (∫ b in Ioc 0 (ℓ*B),sourceTimeTest ℓ B ψ (a+b/ℓ)*v b)=
      ∫ b in Ioc 0 (ℓ*B),ψ (ℓ*a+b)*(∫ t in (0:ℝ)..b,v t) := by
  let k := fun b => sourceTimeTest ℓ B ψ (a+b/ℓ)
  let H := fun b => ∫ t in (0:ℝ)..b,v t
  have dh (b) : HasDerivAt H (v b) b :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
      c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have dk (b) : HasDerivAt k (-ψ (ℓ*a+b)) b := by
    have d : HasDerivAt (fun x => ∫ t in x..(ℓ*B),ψ t) (-ψ (ℓ*a+b)) (ℓ*a+b) :=
      intervalIntegral.integral_hasDerivAt_left (cp.continuous.intervalIntegrable ..)
        cp.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter cp.continuous.continuousAt
    have e : k=(fun x => ∫ t in x..(ℓ*B),ψ t) ∘ (fun x => ℓ*a+x) := by
      funext x
      unfold k sourceTimeTest
      rw [show ℓ*(a+x/ℓ)=ℓ*a+x by field_simp]
      rfl
    rw [e]
    simpa only [one_smul] using d.scomp b ((hasDerivAt_id' b).const_add (ℓ*a))
  have m : Continuous (fun b => -ψ (ℓ*a+b)) :=
    (cp.continuous.comp (continuous_const.add continuous_id')).neg
  have z : k (ℓ*B)=0 := source_time_stop hl sp
    (by rw [mul_div_cancel_left₀ _ hl.ne']; linarith)
  have t := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=0) (b:=ℓ*B)
    (fun x _ => dk x) (fun x _ => dh x) (m.intervalIntegrable ..) (c.intervalIntegrable ..)
  rw [intervalIntegral.integral_of_le (mul_nonneg hl.le hb),
    intervalIntegral.integral_of_le (mul_nonneg hl.le hb),z,show H 0=0 by simp [H] ] at t
  simpa only [zero_mul,mul_zero,sub_zero,zero_sub,neg_mul,integral_neg,neg_neg] using t

end
end SlabHeat3D
