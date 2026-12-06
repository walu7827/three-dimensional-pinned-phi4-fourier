import SlabHeat3D.CollisionTestLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- R1 and R6 (43). The complex extension is bilinear in the two
slots. There is no conjugation of the second slot. -/
def regularCollisionForm (ν : ℝ) (p : 0<ν) (f g : SlabWave → ℂ) :=
  (9*(π:ℂ)/16)*(∫ k,collisionDifference ν f k*collisionDifference ν g k/
    (∏ i,(bareFrequency ν (0,collisionWaves k i):ℂ)^2)
    ∂(regularResonance ν p : Measure FreeWaves))

theorem regular_amplitude_integrable {ν : ℝ} (p : 0<ν) (ℓ l q X : ℝ) :
    Integrable (collisionAmplitude ν ℓ l q X) (regularResonance ν p : Measure FreeWaves) := by
  obtain ⟨_,_,z,_,d⟩ := collision_leg_control p
  obtain ⟨_,_,b⟩ := collision_amplitude_bound p
  exact collision_test_integrable z d _ (b ℓ l q X) (collision_amplitude_cont_at p ℓ l q X)

private theorem width_integral {ν η : ℝ} (h : 0<η) (ℓ l q X : ℝ) :
    regularizedCollision ν ℓ l q η X=
      ∫ k,collisionAmplitude ν ℓ l q X k ∂resonanceMeasure ν η := by
  rw [resonanceMeasure,integral_withDensity_eq_integral_toReal_smul
    (resonance_density_cont ν h).measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [regularizedCollision,ENNReal.toReal_ofReal (resonance_density_nonneg ν h _),
    Complex.real_smul]

/-- Withdrawal with the actual two boundary symbols and the position
average. The common marginal bound also controls the position integral. -/
theorem collision_amplitude_limit {ν : ℝ} (p : 0<ν) (ℓ l q : ℝ) :
    let F := fun X => ∫ k,collisionAmplitude ν ℓ l q X k
      ∂(regularResonance ν p : Measure FreeWaves)
    Integrable F cellLaw ∧
      Tendsto (fun η => ∫ X,regularizedCollision ν ℓ l q η X ∂cellLaw)
        (𝓝[>] 0) (𝓝 (∫ X,F X ∂cellLaw)) := by
  intro F
  obtain ⟨M,m,b⟩ := collision_amplitude_bound p
  obtain ⟨σ,_,_,a,_⟩ := collision_leg_control p
  have t (X) : Tendsto (fun η => regularizedCollision ν ℓ l q η X)
      (𝓝[>] 0) (𝓝 (F X)) := by
    apply (collision_test_limit p _ (b ℓ l q X) (collision_amplitude_cont_at p ℓ l q X)).congr'
    filter_upwards [self_mem_nhdsWithin] with η h
    exact (width_integral h ℓ l q X).symm
  let B := M*σ.real Set.univ
  have bound (η : ℝ) (h : 0<η) (X) : ‖regularizedCollision ν ℓ l q η X‖≤B := by
    rw [width_integral h]
    letI : IsFiniteMeasure (resonanceMeasure ν η) := (finiteResonance ν p η).property
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall (b ℓ l q X))).trans
      (mul_le_mul_of_nonneg_left (collision_leg_mass_bound (a η h)) m)
  have meas (η : ℝ) (h : 0<η) :=
    (collision_width_formula p h ℓ l q).1.aestronglyMeasurable
  have pos : ∀ᶠ η in 𝓝[>] (0:ℝ),0<η := self_mem_nhdsWithin
  constructor
  · let G := fun η => if 0<η then regularizedCollision ν ℓ l q η else 0
    have mg (η) : AEStronglyMeasurable (G η) cellLaw := by
      unfold G
      split
      · exact meas η ‹_›
      · exact aestronglyMeasurable_const
    have mf := aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) mg
      (g := F) (Eventually.of_forall fun X => (t X).congr' (pos.mono
        (fun η h => by simp [G,h])))
    exact Integrable.of_bound mf B (Eventually.of_forall fun X =>
      le_of_tendsto (t X).norm (pos.mono fun η h => bound η h X))
  · exact tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (pos.mono meas) (pos.mono fun η h => Eventually.of_forall (bound η h))
      (integrable_const _) (Eventually.of_forall t)

end
end SlabHeat3D
