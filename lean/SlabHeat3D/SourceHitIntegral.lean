import SlabHeat3D.HistoryOverlap
import SlabHeat3D.BackwardSource
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem integrate_ray {d k : ℝ} (hd : 0<d) (hk : Real.sin k≠0) (X ℓ : ℝ)
    {μ : Measure ℝ} {w : ℝ → ℂ} (iw : Integrable w μ)
    {F : ℝ → ℝ → ℂ} (m : Measurable (Function.uncurry F)) (b : ∀ z u,‖F z u‖≤1) :
    (∫ z,w z*rayRead d X ℓ k false (F z) ∂μ)=
      ∑' j,hitMass d k false j*(∫ z,w z*F z (ℓ*impactTime d X false k j) ∂μ) := by
  let a := hitMass d k false
  let t := fun j => ℓ*impactTime d X false k j
  let H := fun j z => a j*(w z*F z (t j))
  have v (j z) : ‖H j z‖≤‖a j‖*‖w z‖ := by
    simp only [H,norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (b _ _)) (norm_nonneg _)
  have i (j) : Integrable (H j) μ := by
    have h : Measurable (fun z => F z (t j)) := m.comp (measurable_id.prodMk measurable_const)
    exact (iw.norm.const_mul _).mono' ((iw.aestronglyMeasurable.mul
      h.aestronglyMeasurable).const_mul _) (Eventually.of_forall (v j))
  have s : Summable (fun j => ∫ z,‖H j z‖ ∂μ) := by
    refine ((hit_mass_sum hd hk false).summable.mul_right (∫ z,‖w z‖ ∂μ)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_)
    simpa only [integral_const_mul] using integral_mono (i j).norm (iw.norm.const_mul _) (v j)
  calc
    _ = ∫ z,∑' j,H j z ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [rayRead,←tsum_mul_left]
      exact tsum_congr fun j => mul_left_comm _ _ _
    _ = _ := by
      rw [←integral_tsum_of_summable_integral_norm i s]
      exact tsum_congr fun j => integral_const_mul _ _

/-- On every backward flight the physical duration is ℓ times the
crossing clock. Integrating the transform of its atom gives the
same weight as testing its cumulative step against ψ. -/
theorem source_hit_integral {ν ℓ B X : ℝ} (hν : 0<ν) (hl : 0<ℓ)
    (hx : X ∈ Icc (0:ℝ) 1) (w : SlabWave) {β ψ : ℝ → ℂ}
    (ib : Integrable β) (ip : IntegrableOn ψ (Ioc 0 (ℓ*B)))
    (fourierWeight : ∀ a : ℝ,0≤a → (∫ η,β η*portPhase η a)=
      ∫ r in Ioc 0 (ℓ*B),ψ r*hitBy (ℓ*a) r) :
    (∫ η,β η*faceRead ν ℓ X w false (portPhase (η/ℓ)))=
      ∫ r in Ioc 0 (ℓ*B),ψ r*faceRead ν ℓ X w false (fun t => hitBy t r) := by
  rcases w with ⟨a,y,z⟩
  obtain ⟨k,_,e⟩ := AddCircle.eq_coe_Ico a
  subst a
  simp_rw [face_read_ray]
  by_cases hk : Real.sin k=0
  · simp [hk]
  simp only [if_neg hk]
  have hd := limit_mass_positive hν y z
  have m : Measurable (Function.uncurry (fun η => portPhase (η/ℓ))) := by
    unfold Function.uncurry portPhase
    fun_prop
  rw [integrate_ray hd hk X ℓ ib m (fun _ _ => (port_phase_unit _ _).le),
    integrate_ray hd hk X ℓ ip (F:=fun r t => hitBy t r)
      (hit_by_measurable.comp measurable_swap) (fun _ _ => hit_by_bound _ _)]
  apply tsum_congr
  intro j
  have h := hit_duration_nonneg hd hk hx zero_le_one false j
  rw [one_mul] at h
  simp_rw [show ∀ η t : ℝ,portPhase (η/ℓ) (ℓ*t)=portPhase η t from fun η t => by
    unfold portPhase; rw [←mul_assoc,div_mul_cancel₀ _ hl.ne'],fourierWeight _ h]

end
end SlabHeat3D
