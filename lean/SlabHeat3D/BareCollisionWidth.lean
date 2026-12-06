import SlabHeat3D.BareSixSigns
import SlabHeat3D.BarePhaseIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

open private alignment aligned_frequency from SlabHeat3D.CollisionCoordinates
open private width_factor from SlabHeat3D.CollisionWidth

def bareCollisionDensity (ν : ℝ) (h f : SlabWave → ℂ) (k : FreeWaves) :=
  collisionDifference ν h k*collisionDifference ν f k/
    (∏ i,(bareFrequency ν (0,collisionWaves k i):ℂ)^2)

private theorem aligned (ν X : ℝ) (g : Fn) (k : FreeWaves) :
    bareSlotSum ν X g (invertThird k) collisionSigns=
      collisionDifference ν (fun w => g (X,w)) k := by
  apply sum_congr rfl
  intro i _
  rw [bareSignedLeg,aligned_frequency,alignment]
  cases e : collisionSigns i <;> simp [branchAmplitude]

theorem bare_aligned_amplitude (ν X : ℝ) (h f : Fn) (k : FreeWaves) :
    bareAmplitude ν X h f collisionSigns (invertThird k)=
      bareCollisionDensity ν (fun w => h (X,w)) (fun w => f (X,w)) k := by
  simp only [bareAmplitude,aligned,waveDenominator,aligned_frequency,bareCollisionDensity]

theorem bare_width_collision {η : ℝ} (a : 0<η) (ν X : ℝ) (h f : Fn) :
    bareWidth ν X h f η collisionSigns=(π:ℂ)*
      ∫ k,bareCollisionDensity ν (fun w => h (X,w)) (fun w => f (X,w)) k ∂resonanceMeasure ν η := by
  have t : Function.Involutive invertThird := fun k => by simp [invertThird]
  unfold bareWidth
  rw [←bare_free_change _ t invert_third_law,resonanceMeasure,
    integral_withDensity_eq_integral_toReal_smul
      (resonance_density_cont ν a).measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),←integral_const_mul]
  simp only [aligned_phase,bare_aligned_amplitude,width_factor,ENNReal.toReal_ofReal
    (resonance_density_nonneg ν a _),Complex.real_smul,mul_assoc]

theorem bare_width_limit (p : 0<ν) {h f : Fn} (u : Continuous (fun k : SlabWave => h (X,k)))
    (v : Continuous (fun k : SlabWave => f (X,k))) :
    Tendsto (fun η => (3/32:ℂ)*∑ s ∈ twoPairs,bareWidth ν X h f η s) (𝓝[>] 0)
      (𝓝 (regularCollisionForm ν p (fun w => h (X,w)) (fun w => f (X,w)))) := by
  let g := bareCollisionDensity ν (fun w => h (X,w)) (fun w => f (X,w))
  have c : Continuous g := by
    have a : Continuous invertThird := by unfold invertThird; fun_prop
    have e := (bare_amplitude_cont p u v collisionSigns).comp a
    simpa only [Function.comp_def,bare_aligned_amplitude] using e
  obtain ⟨K,b⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have z := collision_test_limit p g (fun k => b k trivial) (fun _ _ => c.continuousAt)
  apply (z.const_mul (9*(π:ℂ)/16)).congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [bare_six_resonances,bare_width_collision hη]
  unfold g
  ring

end
end SlabHeat3D
