import SlabHeat3D.CollisionCoordinates
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

def poissonWidth (η a : ℝ) := η/(π*(η^2+a^2))

def regularizedCollision (ν ℓ l q η X : ℝ) :=
  ∫ k,(poissonWidth η (collisionPhase ν k):ℂ)*collisionAmplitude ν ℓ l q X k ∂freeLaw

private theorem width_factor (η a : ℝ) :
    (resonanceKernel η a:ℂ)=(π:ℂ)*(poissonWidth η a:ℂ) := by
  rw [←Complex.ofReal_mul]
  exact congrArg Complex.ofReal (by
    unfold resonanceKernel poissonWidth
    rw [←div_div,←mul_div_assoc,←mul_div_assoc,mul_comm π η,mul_div_cancel_right₀ _ Real.pi_ne_zero])

private theorem broadened_integrable {ν η : ℝ} (p : 0<ν) (h : 0<η) (ℓ l q : ℝ) (s : FourSigns) :
    Integrable (fun z => (resonanceKernel η (jointPhase ν s z):ℂ)*jointAmplitude ν ℓ l q s z)
      positionWaveLaw := by
  have a := damped_line_integrable (joint_amplitude_integrable p ℓ l q s) (joint_phase_cont ν s) h
  apply a.integral_prod_right.congr
  filter_upwards with z
  simp only [Function.uncurry,dampedLine,←mul_assoc]
  rw [integral_mul_const,damped_cosine_integral h]

theorem collision_width_integrable {ν η : ℝ} (p : 0<ν) (h : 0<η) (ℓ l q : ℝ) :
    Integrable (fun z : PositionWaves => (poissonWidth η (collisionPhase ν z.2):ℂ)*
      collisionAmplitude ν ℓ l q z.1 z.2) positionWaveLaw := by
  have m : MeasurePreserving (fun z : PositionWaves => (z.1,invertThird z.2))
      positionWaveLaw positionWaveLaw := (MeasurePreserving.id cellLaw).prod invert_third_law
  have a := broadened_integrable p h ℓ l q collisionSigns
  have b := (m.integrable_comp a.aestronglyMeasurable).mpr a
  apply (b.const_mul (π:ℂ)⁻¹).congr
  filter_upwards with z
  have e : (π:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  simp only [Function.comp_apply,jointPhase,jointAmplitude,aligned_phase,aligned_amplitude,
    width_factor,←mul_assoc,inv_mul_cancel₀ e,one_mul]

theorem collision_width_formula {ν η : ℝ} (p : 0<ν) (h : 0<η) (ℓ l q : ℝ) :
    Integrable (regularizedCollision ν ℓ l q η) cellLaw ∧
    broadenedTerm ν ℓ l q η collisionSigns=
      (π:ℂ)*(∫ X in (0:ℝ)..1,regularizedCollision ν ℓ l q η X) := by
  have a := collision_width_integrable p h ℓ l q
  refine ⟨a.integral_prod_left,?_⟩
  have t : Function.Involutive invertThird := by intro k; simp [invertThird]
  have v : (∫ X in (0:ℝ)..1,regularizedCollision ν ℓ l q η X)=
      ∫ X,regularizedCollision ν ℓ l q η X ∂cellLaw := by
    rw [cellLaw,integral_Ico_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]
  rw [v,broadenedTerm,←free_change invertThird t invert_third_law]
  simp only [jointPhase,jointAmplitude,aligned_phase,aligned_amplitude,width_factor,mul_assoc]
  rw [integral_const_mul,positionWaveLaw,integral_prod _ a]
  rfl

end
end SlabHeat3D
