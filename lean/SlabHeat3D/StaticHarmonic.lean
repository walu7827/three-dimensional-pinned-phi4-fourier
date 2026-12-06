import SlabHeat3D.StaticNormalization
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)
local notation "J₀" => Set.Icc (0:ℝ) 1
local notation "TG" => Function.HasTemperateGrowth

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "v" => hartreeProfile n M hν hg he hs

theorem static_law_harmonic :
    staticLaw ν g ε v 0=referenceGibbs U := by
  let k := (U).det*((√(2*Real.pi))⁻¹)^(2*Fintype.card I)
  have d := (physical_energy_root_posDef (n:=n) (M:=M) hν hg he hs).det_pos
  have hk : 0<k := by unfold k; positivity
  let f := staticWeight ν g ε v 0
  have h0 : referenceGibbs U=volume.withDensity (fun x => ENNReal.ofReal (k*f x)) := by
    rw [reference_density hν hg he hs]
    simp only [f,static_weight_harmonic]
    rfl
  have hv : ∀ i,0≤v i := fun i => ((physical_hartree_self_consistent hν hg he hs).1 i).1.le
  have ht : (0:ℝ) ∈ J₀ := ⟨le_rfl,zero_le_one⟩
  have hi : Integrable f := static_weight_finite hν hg he v hv ht
  have hr : IsProbabilityMeasure (referenceGibbs U) :=
    by
      have a := reference_gibbs_map (n:=n) (M:=M) hν hg he hs
      rw [←a.map_eq]
      exact Measure.isProbabilityMeasure_map a.measurable.aemeasurable
  have e : k*staticMass ν g ε v 0=1 := by
    have a := hr.measure_univ
    rw [h0,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal (hi.const_mul k)
        (ae_of_all _ fun x => mul_nonneg hk.le (show 0≤f x from (Real.exp_pos _).le)),
      integral_const_mul] at a
    have b := congrArg ENNReal.toReal a
    rw [ENNReal.toReal_ofReal (mul_nonneg hk.le (integral_nonneg
      (fun x => show 0≤f x from (Real.exp_pos _).le))),ENNReal.toReal_one] at b
    exact b
  have hz := static_mass_pos hν hg he v hv ht
  rw [staticLaw,h0]
  congr 1
  funext x
  congr 1
  change f x/_=k*f x
  rw [div_eq_iff hz.ne']
  linear_combination -(f x)*e


end
end SlabHeat3D
