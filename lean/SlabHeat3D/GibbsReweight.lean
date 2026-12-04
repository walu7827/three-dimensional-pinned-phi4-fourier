import SlabHeat3D.GibbsGap
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H₀" => physicalHartree n M hν hg he hs

local notation "C₀" => hartreeProfile n M hν hg he hs
local notation "ρ" => prepRatio hν hg he hs

theorem prep_gibbs_density :
    gibbs n M ν g ε=(referenceGibbs U).withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  let K := (U).det*((√(2*Real.pi))⁻¹)^(2*Fintype.card I)
  let E := fun x : Phase n M => (x.1 ⬝ᵥ (H₀ *ᵥ x.1)+x.2 ⬝ᵥ x.2)/2
  have d : 0<(U).det := (physical_energy_root_posDef hν hg he hs).det_pos
  have k : 0<K := by unfold K; positivity
  have p : 0<partition n M ν g ε := partition_pos hν hg he
  have m : Continuous (fun x : Phase n M =>
      K*Real.exp (-(x.1 ⬝ᵥ (H₀ *ᵥ x.1)+x.2 ⬝ᵥ x.2)/2)) := by
    unfold mulVec dotProduct
    fun_prop
  rw [gibbs,reference_density,←withDensity_mul volume m.measurable.ennreal_ofReal
    (prep_ratio_continuous hν hg he hs).measurable.ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.mul_apply,←ENNReal.ofReal_mul (mul_nonneg k.le (Real.exp_pos _).le),neg_div]
  have e : E x-hamiltonian ν g ε x.1 x.2=tiltEnergy ε C₀ x.1 :=
    energy_gap ν g ε C₀ x
  change ENNReal.ofReal (Real.exp (-hamiltonian ν g ε x.1 x.2)/partition n M ν g ε)=
    ENNReal.ofReal (K*Real.exp (-E x)*((partition n M ν g ε*K)⁻¹*Real.exp (tiltEnergy ε C₀ x.1)))
  rw [←e,Real.exp_sub,Real.exp_neg,Real.exp_neg]
  congr 1
  field_simp [k.ne',p.ne',Real.exp_ne_zero]

theorem prep_sample_density :
    preparedLaw n M ν g ε=(referenceLaw U).withDensity (fun z => ENNReal.ofReal (ρ z.1)) := by
  rw [preparedLaw,prep_gibbs_density hν hg he hs,
    prod_withDensity_left (prep_ratio_continuous hν hg he hs).measurable.ennreal_ofReal]
  rfl

theorem prep_transfer (F : PreparedSample n M → ℝ) :
    (Integrable F (preparedLaw n M ν g ε) ↔
      Integrable (fun z => ρ z.1*F z) (referenceLaw U)) ∧
    (∫ z, F z ∂preparedLaw n M ν g ε)=∫ z, ρ z.1*F z ∂referenceLaw U := by
  have m : Measurable (fun z : PreparedSample n M => ENNReal.ofReal (ρ z.1)) :=
    ((prep_ratio_continuous hν hg he hs).measurable.comp measurable_fst).ennreal_ofReal
  have b : ∀ᵐ z ∂referenceLaw U, ENNReal.ofReal (ρ z.1)<⊤ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have a (x : Phase n M) := (prep_ratio_pos hν hg he hs x).le
  rw [prep_sample_density hν hg he hs,integrable_withDensity_iff_integrable_smul' m b,
    integral_withDensity_eq_integral_toReal_smul m b]
  simp only [ENNReal.toReal_ofReal (a _),smul_eq_mul,iff_self,and_self]

theorem prep_normalized :
    Integrable (fun z => ρ z.1) (referenceLaw U) ∧
      (∫ z, ρ z.1 ∂referenceLaw U)=1 := by
  letI : IsProbabilityMeasure (preparedLaw n M ν g ε) := by
    letI : IsProbabilityMeasure (gibbs n M ν g ε) := gibbs_probability hν hg he
    unfold preparedLaw
    infer_instance
  obtain ⟨a,b⟩ := prep_transfer (n:=n) (M:=M) hν hg he hs (fun _ => 1)
  simpa using And.intro (a.mp (integrable_const 1)) b.symm


end
end SlabHeat3D
