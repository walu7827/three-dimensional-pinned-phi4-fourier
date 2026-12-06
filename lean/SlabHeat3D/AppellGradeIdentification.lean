import SlabHeat3D.AppellFiltration
import SlabHeat3D.GibbsPolynomialGrade
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)

def factorialInput {X : Type*} (K : (Fin k → X) → ℂ) (a : Fin k → X) :=
  (Real.sqrt (k.factorial:ℝ):ℂ)*K a

def lowerEvaluation (B : Matrix I I ℝ) (m : Measure Ph) (z : T → ℂ) (x : Ph) :=
  ∑ a,(normalizedAppell B m a x:ℂ)*z a

theorem lower_evaluation_poly (B : Matrix I I ℝ) (m : Measure Ph) (z : T → ℂ) :
    lowerEvaluation B m z ∈ phasePolys n M L := by
  have e : lowerEvaluation B m z=∑ a,z a • (fun x => (normalizedAppell B m a x:ℂ)) := by
    funext x
    simp only [lowerEvaluation,sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (normalized_appell_poly B m a)

theorem appell_tensor_leading (B : Matrix I I ℝ) (m : Measure Ph) [IsProbabilityMeasure m]
    (K : (Fin (L+1) → J) → ℂ) :
    energyAppellTensor B m K-energyTop B K ∈ phasePolys n M L := by
  have e : energyAppellTensor B m K-energyTop B K=
      ∑ a,K a • (fun x => (energyAppell B m a x:ℂ)-(slotWeight (energyChart B x) a:ℂ)) := by
    funext x
    simp only [Pi.sub_apply,energyAppellTensor,energyTop,←sum_sub_distrib,sum_apply,Pi.smul_apply,
      smul_eq_mul,mul_sub,mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (energy_appell_leading B m a)

theorem factorial_input_evaluation (B : Matrix I I ℝ) (m : Measure Ph)
    (K : (Fin k → J) → ℂ) :
    appellCombination B m (topColumns J k) (factorialInput K)=energyAppellTensor B m K := by
  have pos : 0<Real.sqrt (k.factorial:ℝ) := by positivity
  have ne : (Real.sqrt (k.factorial:ℝ):ℂ)≠0 := by exact_mod_cast pos.ne'
  funext x
  apply sum_congr rfl
  intro a _
  change ((energyAppell B m a x/Real.sqrt (k.factorial:ℝ):ℝ):ℂ)*
    ((Real.sqrt (k.factorial:ℝ):ℂ)*K a)=_
  rw [Complex.ofReal_div,←mul_assoc,div_mul_cancel₀ _ ne]

/-- The single projection solves the original orthogonality problem,
including every complex lower polynomial and integrability of the pairing. -/
theorem appell_residual_grade (K : (Fin (L+1) → J) → ℂ) (z : symmetricDegrees J L)
    (hz : lowAppellOrthogonal hν hg he hs (Nat.lt_succ_self L) (factorialInput K) z) :
    IsGibbsGrade U γ K (energyAppellTensor U γ K-lowerEvaluation U γ z.val) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  constructor
  · rw [sub_right_comm]
    exact Submodule.sub_mem _ (appell_tensor_leading U γ K) (lower_evaluation_poly U γ z.val)
  rw [←appell_span_phase_polys U γ U⁻¹ (physical_energy_root_inverse hν hg he hs).1]
  apply Submodule.span_le.mpr
  rintro f ⟨a,rfl⟩
  let p := principalRows J (Nat.le_succ L)
  have b := appell_combination_row hν hg he hs (p a) (topColumns J (L+1)) (factorialInput K)
  have c := appell_combination_row hν hg he hs (p a) p z.val
  rw [←factorial_input_evaluation]
  change Integrable _ γ ∧ (∫ x,conj (normalizedAppell U γ a x:ℂ)*(_-_) ∂γ)=0
  constructor
  · simp only [Pi.sub_apply,Complex.conj_ofReal,mul_sub]
    exact b.1.sub c.1
  · simp only [Complex.conj_ofReal]
    exact hz a

theorem exists_unique_gibbs_grade {b : ℕ} {C : ℝ} (hb : L+1≤b)
    (hc : max 0 (degreeExponent ν g)≤C) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    (K : (Fin (L+1) → J) → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t) :
    ∃! f,IsGibbsGrade U γ K f := by
  obtain ⟨z,hz,_,_⟩ := low_appell_projection hν hg he hs (Nat.lt_succ_self L) hb hc small
    (factorialInput K) (by intro p t; simp only [factorialInput,hk])
  have e := appell_residual_grade hν hg he hs K z hz
  exact ⟨_,e,fun _ h => gibbs_grade_unique hν hg he h e⟩

end
end SlabHeat3D
