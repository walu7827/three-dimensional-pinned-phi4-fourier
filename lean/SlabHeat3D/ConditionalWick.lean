import SlabHeat3D.HarmonicTransitionLaw
import SlabHeat3D.FreeWickExpansion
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

/-- R9 §3, a mixed coefficient of the conditional Wick generating
function, with the initial state held fixed. -/
theorem conditional_wick_leg (ht : 0≤t) (a : Fin k → J) (x : Ph) :
    Integrable (fun w => energyAppell U ρ a (referencePath U (x,w) t)) (bathLaw M) ∧
    (∫ w,energyAppell U ρ a (referencePath U (x,w) t) ∂bathLaw M)=
      ∑ b,tensorEntry (coefficientEntry U t) b a*energyAppell U ρ b x := by
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  let F := fun i => freeEnergyLeg U t (a i)
  let G := fun i => noiseEnergyLeg U t (a i)
  have c := conditional_label_series F G
    (free_energy_block hν hg he hs t a).label_integrable
    (noise_energy_block U ht a).label_integrable x univ
  have e : (fun w => energyAppell U ρ a (referencePath U (x,w) t))=ᵐ[bathLaw M]
      fun w => appellCoefficient ((ρ).prod (bathLaw M)) (addedLabels F G) univ (x,w) := by
    filter_upwards [reference_energy_path (n:=n) (M:=M) hν hg he hs] with w h
    have p : labelProduct (fun i y => energyChart U y (a i)) (referencePath U (x,w) t)=
        labelProduct (addedLabels F G) (x,w) := by
      funext b
      exact prod_congr rfl fun i _ => h x t (a i)
    unfold energyAppell appellCoefficient
    rw [p,←harmonic_transition_moments hν hg he hs ht a]
  exact ⟨c.1.congr e.symm,(integral_congr_ae e).trans
    (c.2.trans (free_wick_expansion hν hg he hs t a x))⟩

/-- The reference transition acts by averaging the specified bath
paths, for each deterministic initial state. -/
def harmonicTransition (V : Mat) (t : ℝ) (f : Ph → ℂ) (x : Ph) :=
  ∫ w,f (referencePath V (x,w) t) ∂bathLaw M

theorem harmonic_wick_integrable (ht : 0≤t) (K : ComplexSlots J k) (x : Ph) :
    Integrable (fun w => energyAppellTensor U ρ K (referencePath U (x,w) t)) (bathLaw M) :=
  integrable_finset_sum _ fun a _ =>
    (conditional_wick_leg hν hg he hs ht a x).1.ofReal.mul_const _

/-- R9 §3. Every leg is propagated by S(t)ᵀ, simultaneously at
arbitrary degree. This equality holds at each initial state. -/
theorem harmonic_wick_transition (ht : 0≤t) (K : ComplexSlots J k) :
    harmonicTransition U t (energyAppellTensor U ρ K)=
      energyAppellTensor U ρ (propagateSlots U t K) := by
  funext x
  have i (a : Fin k → J) : Integrable (fun w =>
      (energyAppell U ρ a (referencePath U (x,w) t):ℂ)*K a) (bathLaw M) :=
    (conditional_wick_leg hν hg he hs ht a x).1.ofReal.mul_const _
  unfold harmonicTransition energyAppellTensor propagateSlots
  rw [integral_finset_sum _ (fun a _ => i a)]
  simp only [integral_mul_const,integral_complex_ofReal,
    (conditional_wick_leg hν hg he hs ht _ x).2,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end
end SlabHeat3D
