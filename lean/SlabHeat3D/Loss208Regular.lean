import SlabHeat3D.Loss208Signs
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
local notation "ρ" => (regularResonance ν p : Measure FreeWaves)
variable {f : SlabWave → ℂ}

open private aligned_frequency from SlabHeat3D.CollisionCoordinates
open private width_factor from SlabHeat3D.CollisionWidth

def marginal208 (ν : ℝ) (f : SlabWave → ℂ) (k : FreeWaves) :=
  f k.1 / ((bareFrequency ν (0,k.2.1):ℂ)^2*(bareFrequency ν (0,k.2.2):ℂ)^2*
    (bareFrequency ν (0,k.1+k.2.1-k.2.2):ℂ)^2)

theorem align208 (f : SlabWave → ℂ) (k : FreeWaves) :
    weight208 ν f (invertThird k)=marginal208 ν f k := by
  have e := aligned_frequency ν 0 k 3
  change bareFrequency ν (0,lastWave (invertThird k))=bareFrequency ν (0,k.1+k.2.1-k.2.2) at e
  rw [weight208,e,marginal208]
  simp only [invertThird,show bareFrequency ν (0,-k.2.2)=bareFrequency ν (0,k.2.2) from reverse_frequency ν (0,k.2.2)]

include p in
theorem regular_test208 {g : FreeWaves → ℂ} (c : Continuous g) :
    Tendsto (fun u => ∫ k,g k ∂resonanceMeasure ν u) (𝓝[>] 0) (𝓝 (∫ k,g k ∂ρ)) := by
  obtain ⟨_,h⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  exact collision_test_limit p g (fun k => h k trivial) (fun _ _ => c.continuousAt)

include p in
theorem aligned_limit208 (c : Continuous f) :
    Tendsto (fun u => width208 ν f u (true,false,false)) (𝓝[>] 0)
      (𝓝 ((π:ℂ)*(∫ k,marginal208 ν f k ∂ρ))) := by
  have a : Continuous (marginal208 ν f) := by
    rw [show marginal208 ν f=weight208 ν f ∘ invertThird from funext fun k => (align208 f k).symm]
    exact (weight_cont208 p c).comp (by unfold invertThird; fun_prop)
  apply ((regular_test208 p a).const_mul (π:ℂ)).congr'
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0<u)
  have t : Function.Involutive invertThird := fun k => by simp [invertThird]
  unfold width208
  rw [←bare_free_change _ t invert_third_law,resonanceMeasure,
    integral_withDensity_eq_integral_toReal_smul
      (resonance_density_cont ν hu).measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),←integral_const_mul]
  simp only [show signs208 (true,false,false)=collisionSigns from rfl,aligned_phase,
    align208,width_factor,ENNReal.toReal_ofReal (resonance_density_nonneg ν hu _),
    Complex.real_smul,mul_assoc]

end
end SlabHeat3D.EulerSum
