import SlabHeat3D.CollisionAmplitudeLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- R6 (54), including integrability of the position average. The
half-line time integration is taken after the position average. The two
complex slots stay in their original order with the prescribed sign. -/
theorem first_collision_local_form {ν ℓ : ℝ} (p : 0<ν) (h : 0≤ℓ) (l q : ℝ) :
    let Q := fun X => regularCollisionForm ν p
      (fun w => faceImpactSymbol ν ℓ l q (X,w) true)
      (fun w => faceImpactSymbol ν ℓ l q (X,w) false)
    Integrable Q cellLaw ∧
      (∫ u in Set.Ioi (0:ℝ),averagedFour ν ℓ l q u)=
        -(∫ X in (0:ℝ)..1,Q X) := by
  intro Q
  let F := fun X => ∫ k,collisionAmplitude ν ℓ l q X k
    ∂(regularResonance ν p : Measure FreeWaves)
  obtain ⟨m,t⟩ := collision_amplitude_limit p ℓ l q
  refine ⟨m.const_mul (9*(π:ℂ)/16),?_⟩
  have avg (f : ℝ → ℂ) : (∫ X in (0:ℝ)..1,f X)=∫ X,f X ∂cellLaw := by
    rw [cellLaw,integral_Ico_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]
  have a := resonance_time_limit p h l q
  simp_rw [avg] at a
  have e : (∫ u in Set.Ioi (0:ℝ),averagedFour ν ℓ l q u)=
      (-9*(π:ℂ)/16)*(∫ X,F X ∂cellLaw) :=
    tendsto_nhds_unique a (t.const_mul _)
  rw [e,avg]
  change _= -(∫ X,(9*(π:ℂ)/16)*F X ∂cellLaw)
  rw [integral_const_mul]
  ring

end
end SlabHeat3D
