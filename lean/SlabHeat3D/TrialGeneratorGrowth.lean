import SlabHeat3D.KickFaceCovariance

namespace SlabHeat3D
open MeasureTheory Function
open scoped BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

@[local fun_prop] private theorem temperate_positionD (s : Site n M) {f : Phase n M → ℝ} (hf : HasTemperateGrowth f) :
    HasTemperateGrowth (positionD s f) := phase_direction_temperate hf _
@[local fun_prop] private theorem temperate_momentumD (s : Site n M) {f : Phase n M → ℝ} (hf : HasTemperateGrowth f) :
    HasTemperateGrowth (momentumD s f) := phase_direction_temperate hf _
attribute [local fun_prop] phase_momentum_temperate

theorem physical_trial_generator_temperate (ν g ε d : ℝ) {f : Phase n M → ℝ} (hf : HasTemperateGrowth f) :
    HasTemperateGrowth (generator ν g ε d f) := by
  have he : HasTemperateGrowth (fun x : Phase n M => hamiltonian ν g ε x.1 x.2) :=
    phase_energy_temperate ν g ε
  unfold generator hamiltonDrift reservoir
  fun_prop

theorem physical_trial_drift_temperate (ν g ε : ℝ) {f : Phase n M → ℝ} (hf : HasTemperateGrowth f) :
    HasTemperateGrowth (fun x => fderiv ℝ f x (slabDrift ν g ε x)) := by
  have eq (x) : fderiv ℝ f x (slabDrift ν g ε x) = generator ν g ε 0 f x-
      ((∑ a : Face M,momentumD (left a) (momentumD (left a) f) x)+
      (∑ a : Face M,momentumD (right a) (momentumD (right a) f) x)) := by
    rw [generator_from_slabDrift]; ring
  simp_rw [eq]
  have := physical_trial_generator_temperate ν g ε 0 hf
  fun_prop

theorem physical_trial_L2 {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {f : Phase n M → ℝ} (hf : HasTemperateGrowth f) : MemLp f 2 (gibbs n M ν g ε) := by
  apply (memLp_two_iff_integrable_sq hf.1.continuous.measurable.aestronglyMeasurable).mpr
  simpa only [pow_two] using (physical_temperate_integrable hν hg hε (hf.mul hf)).1

end
end SlabHeat3D
