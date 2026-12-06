import SlabHeat3D.KernelLift
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Set

/-- No frequency cutoff, either sign, including short times. -/
theorem scalar_decay {a b : ℝ} (ha : 0<a) :
    ∃ C : ℝ, 0<C ∧ ∀ m ∈ Icc a b, ∀ t : ℝ, 0≤t → ∀ s k,
      dispersionWeight t*‖scalarKernel m (waveSign s) t k‖≤C := by
  obtain ⟨R,rp,far⟩ := scalar_outside_velocity (D := b) ha
  obtain ⟨K,kp,near⟩ := bounded_kernel_decay (b := b) ha R
  have wp := dispersion_weight_pos zero_le_one
  refine ⟨K+4+dispersionWeight 1,by positivity,?_⟩
  intro m hm t ht s k
  have pos := dispersion_weight_pos ht
  by_cases long : 1≤t
  swap
  · apply (mul_le_of_le_one_right pos.le (scalar_kernel_unit_bound ..)).trans
    exact le_add_of_nonneg_of_le (by positivity) (dispersion_weight_mono ht (lt_of_not_ge long).le)
  have one (q : FrequencyTriple) :
      dispersionWeight t*‖scalarKernel m (-1) t q‖≤K+4+dispersionWeight 1 := by
    by_cases v : boundedVelocity R t q
    · linarith only [wp,near m hm t long q v]
    have h := (mul_le_mul_of_nonneg_left (far m hm t ht q v) pos.le).trans (dispersion_exp_bound ht)
    linarith only [kp,wp,h]
  cases s
  · exact one k
  · have e := one (-k)
    rw [scalar_kernel_conj,Complex.norm_conj] at e
    exact e

/-- The weighted periodic bound for the actual strip class of reflected
path amplitudes. One constant works before choosing the strip or weight. -/
theorem strip_amplitude_decay {a b : ℝ} (ha : 0<a) :
    ∃ C : ℝ, 0<C ∧ ∀ m ∈ Icc a b, ∀ t : ℝ, 0≤t → ∀ s k,
      ∀ r K : ℝ, 0<r → 0≤K → ∀ f, TripleStrip r K f →
      dispersionWeight t*‖tripleAverage (fun z =>
        character3 k z*latticePhase m (waveSign s) t z*realTrace f z)‖≤K*spectralMass r^3*C := by
  obtain ⟨C,p,h⟩ := scalar_decay (b := b) ha
  refine ⟨C,p,?_⟩
  intro m hm t ht s k r K rp kp f hf
  have w := dispersion_weight_pos ht
  have bare (q) : ‖scalarKernel m (waveSign s) t q‖≤C/dispersionWeight t :=
    (le_div_iff₀ w).mpr (by rw [mul_comm]; exact h m hm t ht s q)
  have bound := remove_periodic_amplitude rp kp (div_nonneg p.le w.le) hf
    (continuous_lattice_phase m (waveSign s) t) (lattice_phase_norm m (waveSign s) t) bare k
  rw [mul_comm,←le_div_iff₀ w]
  simpa only [mul_div_assoc] using bound

theorem local_scalar_dispersion {ν : ℝ} (hν : 0<ν) : LocalScalarDispersion ν := by
  intro R _
  obtain ⟨K,p,h⟩ := bounded_kernel_decay (b := ν^2+1) (sq_pos_of_pos hν) R
  exact ⟨1,K,one_pos,p,h⟩
end Dispersion

end
end SlabHeat3D
