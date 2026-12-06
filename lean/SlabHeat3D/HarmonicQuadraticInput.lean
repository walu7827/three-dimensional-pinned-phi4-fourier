import SlabHeat3D.ConditionalWick
import SlabHeat3D.QuadraticWickChart
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "ρ" => referenceGibbs U
variable {t : ℝ}

theorem harmonic_two_transition (ht : 0≤t) (H : J → J → ℂ) (x : Ph) :
    harmonicTransition U t (fun y => wickTwo H (energyChart U y)) x=
      wickTwo (transportedHessian U H t) (energyChart U x) := by
  rw [←harmonic_two_tensor hν hg he hs,harmonic_wick_transition hν hg he hs ht,
    transport_half_slots,harmonic_two_tensor hν hg he hs]

theorem harmonic_sigma_transition (ht : 0≤t) (x : Ph) :
    harmonicTransition U t (fun y => (sigma y.2:ℂ)) x=wickTwo (faceTimeHessian U t) (energyChart U x) := by
  simp_rw [←face_initial_sigma U,harmonic_two_transition hν hg he hs ht,transport_face]

/-- Absolute time integrability for the two Wick integrals in R13 (111). -/
theorem phase_wick_integrable {s : Set ℝ} {H : ℝ → J → J → ℂ}
    (h : ∀ a b,IntegrableOn (fun r => H r a b) s) (ξ : ℝ) (z : J → ℝ) :
    IntegrableOn (fun r => portPhase ξ r*wickTwo (H r) z) s := by
  simp only [wickTwo,mul_left_comm (portPhase ξ _) (1/2:ℂ)]
  apply Integrable.const_mul
  simp only [mul_sum,←mul_assoc (portPhase ξ _) (H _ _ _)]
  apply integrable_finset_sum; intro a _
  apply integrable_finset_sum; intro b _
  apply Integrable.mul_const
  refine (h a b).norm.mono' ((phase_cont ξ).aestronglyMeasurable.mul (h a b).aestronglyMeasurable) ?_
  filter_upwards with r
  simp [port_phase_unit]

/-- The half-line input of (111) with the original signed source. -/
theorem harmonic_face_input (η : ℝ) (x : Ph) :
    IntegrableOn (fun s => portPhase (η/n) s*harmonicTransition U s (fun y => (sigma y.2:ℂ)) x)
      (Ioi 0) ∧
    (∫ s in Ioi 0,portPhase (η/n) s*harmonicTransition U s (fun y => (sigma y.2:ℂ)) x)=
      energyAppellTensor U ρ (halfSlots (faceHessian U (η/n))) x := by
  have e : (fun s => portPhase (η/n) s*harmonicTransition U s (fun y => (sigma y.2:ℂ)) x)
      =ᵐ[volume.restrict (Ioi 0)]
      fun s => portPhase (η/n) s*wickTwo (faceTimeHessian U s) (energyChart U x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s h
    rw [harmonic_sigma_transition hν hg he hs (le_of_lt h)]
  refine ⟨(phase_wick_integrable (face_time_integrable hν hg he hs) _ _).congr e.symm,?_⟩
  rw [integral_congr_ae e,harmonic_two_tensor hν hg he hs]
  simp_rw [face_wick_integral hν hg he hs,transport_face]

/-- The finite input of (111) before choosing the R12 frame matrix. -/
theorem harmonic_bulk_input (H : J → J → ℂ) (B η : ℝ) (x : Ph) :
    let f := fun s => portPhase (η/n) s*harmonicTransition U s (fun y => wickTwo H (energyChart U y)) x
    IntegrableOn f (Ioc 0 (B*n)) ∧
    (n:ℂ)⁻¹*(∫ s in Ioc 0 (B*n),f s)=
      energyAppellTensor U ρ (halfSlots (bulkHessian U H B (η/n))) x := by
  intro f
  have e : f=ᵐ[volume.restrict (Ioc 0 (B*n))]
      fun s => portPhase (η/n) s*wickTwo (transportedHessian U H s) (energyChart U x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
    unfold f
    rw [harmonic_two_transition hν hg he hs h.1.le]
  have i (a b : J) : IntegrableOn (fun r => transportedHessian U H r a b) (Ioc 0 (B*n)) :=
    (transport_cont U H a b).integrableOn_Ioc (a:=0) (b:=B*n)
  refine ⟨(phase_wick_integrable i _ _).congr e.symm,?_⟩
  rw [integral_congr_ae e,harmonic_two_tensor hν hg he hs]
  exact (bulk_wick_integral U H B _ _).symm

end
end SlabHeat3D
