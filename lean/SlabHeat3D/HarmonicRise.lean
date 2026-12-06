import SlabHeat3D.HarmonicTopProjection
import SlabHeat3D.HartreePerturbation
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "ρ" => referenceGibbs U
variable {t : ℝ}
open scoped ComplexConjugate
local notation "cH" => hartreeProfile n M hν hg he hs

/-- R9 §3. All lower contractions and the Hartree subtraction are
retained in the residual. No symmetry assumption on the representative
of the input tensor is needed by energy_insert_exact. -/
theorem harmonic_force_rise {f : Ph → ℂ} {K : ComplexSlots J (k+1)}
    (hf : IsTopWickProjection U f K) :
    IsTopWickProjection U (hartreePerturbation cH f) (complexRaise U⁻¹ K) := by
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  have a : f-energyTop U K ∈ phasePolys n M k := by
    simpa only [sub_add_sub_cancel] using
      (phasePolys n M k).add_mem hf.1 (appell_tensor_leading U ρ K)
  have p := phase_polys_growth (parts_phase (top_degree_parts U K))
  have q : Function.HasTemperateGrowth f := by
    simpa only [sub_add_cancel] using (phase_polys_growth a).add p
  have b := hartree_perturbation_degree cH a
  rw [hartree_perturbation_sub _ q p] at b
  have c := phase_polys_mono (show k+1≤k+2 by omega)
    (hartree_top_remainder cH U U⁻¹ (physical_energy_root_inverse hν hg he hs).1 K)
  apply harmonic_projection_of_lower hν hg he hs
  have d := (phasePolys n M (k+2)).add_mem b c
  rw [sub_add_sub_cancel] at d
  simpa only [sub_sub_sub_cancel_right] using
    (phasePolys n M (k+2)).sub_mem d (appell_tensor_leading U ρ (complexRaise U⁻¹ K))

theorem harmonic_propagate_top (ht : 0≤t) {f : Ph → ℂ} {K : ComplexSlots J (k+1)}
    (hf : IsTopWickProjection U f K) :
    IsTopWickProjection U (harmonicTransition U t f) (propagateSlots U t K) := by
  obtain ⟨i,h⟩ := harmonic_transition_lower hν hg he hs ht hf.1
  have e : harmonicTransition U t f=
      harmonicTransition U t (f-energyAppellTensor U ρ K)+
      harmonicTransition U t (energyAppellTensor U ρ K) := by
    funext x
    rw [Pi.add_apply,harmonicTransition,harmonicTransition,harmonicTransition,
      ←integral_add (i x) (harmonic_wick_integrable hν hg he hs ht K x)]
    simp only [Pi.sub_apply,sub_add_cancel]
  apply harmonic_projection_of_lower hν hg he hs
  rwa [e,harmonic_wick_transition hν hg he hs ht,add_sub_cancel_right]

end
end SlabHeat3D
