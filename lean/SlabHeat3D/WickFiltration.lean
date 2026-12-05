import SlabHeat3D.HarmonicFourthInput
import SlabHeat3D.AppellGradeIdentification
import SlabHeat3D.HarmonicFactorial
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "ρ" => referenceGibbs U
variable {t : ℝ}
open scoped ComplexConjugate

theorem wick_tensor_mem (V : Mat) (m : Measure Ph) (K : ComplexSlots J k) :
    energyAppellTensor V m K ∈ phasePolys n M k := by
  have e : energyAppellTensor V m K=∑ a,K a • (fun x => (energyAppell V m a x:ℂ)) := by
    funext x
    simp only [energyAppellTensor,sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (energy_appell_subset_poly V m a univ (by simp))

theorem wick_span_le (W : Submodule ℂ (Ph → ℂ))
    (hw : ∀ d≤k,∀ K : ComplexSlots J d,energyAppellTensor U ρ K ∈ W) :
    phasePolys n M k ≤ W := by
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  rw [←appell_span_phase_polys U ρ U⁻¹ (physical_energy_root_inverse hν hg he hs).1]
  apply Submodule.span_le.mpr
  rintro f ⟨a,rfl⟩
  have h := hw a.1.val (Nat.le_of_lt_succ a.1.isLt)
    (fun b => if b=a.2 then ((Real.sqrt (a.1.val.factorial:ℝ))⁻¹:ℝ) else 0)
  unfold energyAppellTensor at h
  simpa [normalizedAppell,div_eq_mul_inv] using h

/-- R9 §3. Propagating the lower Wick terms cannot create a new
highest term. The bath integrals exist for every initial state. -/
theorem harmonic_transition_lower (ht : 0≤t) {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) :
    (∀ x,Integrable (fun w => f (referencePath U (x,w) t)) (bathLaw M)) ∧
      harmonicTransition U t f ∈ phasePolys n M k := by
  let W : Submodule ℂ (Ph → ℂ) := {
    carrier := {p | (∀ x,Integrable (fun w => p (referencePath U (x,w) t)) (bathLaw M)) ∧
      harmonicTransition U t p ∈ phasePolys n M k}
    zero_mem' := by
      have e : harmonicTransition U t 0=0 := by funext x; simp [harmonicTransition]
      simp [e]
    add_mem' := by
      rintro p q ⟨ip,hp⟩ ⟨iq,hq⟩
      refine ⟨fun x => (ip x).add (iq x),?_⟩
      have e : harmonicTransition U t (p+q)=harmonicTransition U t p+harmonicTransition U t q :=
        funext fun x => integral_add (ip x) (iq x)
      rw [e]
      exact Submodule.add_mem _ hp hq
    smul_mem' := by
      rintro z p ⟨ip,hp⟩
      refine ⟨fun x => (ip x).const_mul z,?_⟩
      have e : harmonicTransition U t (z • p)=z • harmonicTransition U t p :=
        funext fun x => integral_const_mul _ _
      rw [e]
      exact Submodule.smul_mem _ _ hp }
  suffices h : phasePolys n M k ≤ W from h hf
  apply wick_span_le hν hg he hs
  intro d hd K
  refine ⟨harmonic_wick_integrable hν hg he hs ht K,?_⟩
  rw [harmonic_wick_transition hν hg he hs ht]
  exact phase_polys_mono hd (wick_tensor_mem _ _ _)

end
end SlabHeat3D
