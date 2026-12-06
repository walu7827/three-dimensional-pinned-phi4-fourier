import SlabHeat3D.RemoveTimeDamping
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

def broadenedTerm (ν ℓ l q η : ℝ) (s : FourSigns) :=
  ∫ z,(resonanceKernel η (jointPhase ν s z):ℂ)*jointAmplitude ν ℓ l q s z ∂positionWaveLaw

/-- R6 after (53). Damping permits Fubini on each sign separately. -/
theorem damped_four_formula {ν η : ℝ} (p : 0<ν) (h : 0<η) (ℓ l q : ℝ) :
    (∫ u in Ioi (0:ℝ),(Real.exp (-η*u):ℂ)*averagedFour ν ℓ l q u)=
    (-3/32:ℂ)*∑ s,broadenedTerm ν ℓ l q η s := by
  have a (s) := damped_average_integrable (joint_amplitude_integrable p ℓ l q s)
    (joint_phase_cont ν s) h
  have e (u : ℝ) : (Real.exp (-η*u):ℂ)*averagedFour ν ℓ l q u=
      (-3/32:ℂ)*∑ s,(Real.exp (-η*u):ℂ)*jointCosine ν ℓ l q s u := by
    rw [averaged_four_product p,mul_left_comm,mul_sum]
  simp_rw [e]
  unfold jointCosine
  rw [integral_const_mul,integral_finset_sum _ (fun s _ => a s)]
  exact congrArg (fun z : ℂ => (-3/32:ℂ)*z) (sum_congr rfl fun s _ =>
    damped_average_eq (joint_amplitude_integrable p ℓ l q s) (joint_phase_cont ν s) h)

/-- The sum of the broadened terms converges to the original
half-line integral. Identifying the limiting surface still requires
the resonance measure argument. -/
theorem broadened_time_limit {ν ℓ : ℝ} (p : 0<ν) (h : 0≤ℓ) (l q : ℝ) :
    Tendsto (fun η => (-3/32:ℂ)*∑ s,broadenedTerm ν ℓ l q η s) (𝓝[>] 0)
      (𝓝 (∫ u in Ioi (0:ℝ),averagedFour ν ℓ l q u)) := by
  apply (remove_time_damping (averaged_time_integrable p h l q)).congr'
  filter_upwards [self_mem_nhdsWithin] with η e
  exact damped_four_formula p e ℓ l q

end
end SlabHeat3D
