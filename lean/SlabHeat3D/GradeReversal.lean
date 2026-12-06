import SlabHeat3D.DiagonalStarComparison
import SlabHeat3D.GradeAdjoint
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial Ph
local notation "TG" => Function.HasTemperateGrowth
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "Θ" => momentumReverse (n:=n) (M:=M)
local notation "L" => equilibriumAction ν g ε
variable {B : Matrix (Site n M) (Site n M) ℝ}


theorem phase_comp_linear {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) (A : Ph →L[ℝ] Ph) :
    f ∘ A ∈ phasePolys n M k := by
  unfold phasePolys at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d,hd,p,hp,rfl⟩ := h
    exact Submodule.subset_span ⟨d,hd,p ∘ A,hp.comp_linear A,rfl⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ a b => exact Submodule.add_mem _ a b
  | smul c _ _ a => exact Submodule.smul_mem _ c a

/-- Transport the defining tests and the leading term together. -/
theorem grade_involution {m : Measure Ph} (A : Ph →L[ℝ] Ph)
    (inv : Function.Involutive A) (mp : MeasurePreserving A m m)
    {K H : (Fin (k+1) → J) → ℂ} (top : energyTop B K ∘ A=energyTop B H)
    {f : Ph → ℂ} (hf : IsGibbsGrade B m K f) :
    IsGibbsGrade B m H (f ∘ A) := by
  constructor
  · rw [←top]
    exact phase_comp_linear hf.1 A
  intro p hp
  obtain ⟨hi,hz⟩ := hf.2 (phase_comp_linear hp A)
  let q := fun x => conj ((p ∘ A) x)*f x
  have eq : (fun x => conj (p x)*(f ∘ A) x)=q ∘ A := by
    funext x; simp only [q,Function.comp_apply,inv x]
  change Integrable _ m ∧ (∫ x,conj (p x)*(f ∘ A) x ∂m)=0
  rw [eq]
  refine ⟨mp.integrable_comp_of_integrable hi,?_⟩
  have hq : Integrable q (Measure.map A m) := mp.map_eq.symm ▸ (show Integrable q m from hi)
  exact (integral_map mp.aemeasurable hq.aestronglyMeasurable).symm.trans
    (by rw [mp.map_eq]; exact hz)

def momentumSign (u : J) : ℝ := Sum.elim (fun _ => 1) (fun _ => -1) u

/-- The tensor power of momentum reversal in R20 energy coordinates. -/
def reverseTensor (K : symmetricTensors J k) : symmetricTensors J k :=
  ⟨fun t => (slotWeight momentumSign t:ℂ)*K.val t,by
    intro p t
    have eq : slotWeight momentumSign (slotPerm p t)=slotWeight momentumSign t :=
      Equiv.prod_comp p (fun i => momentumSign (t i))
    dsimp only
    rw [eq,K.property p t]⟩

omit [NeZero M] in
theorem reverse_tensor_twice (K : symmetricTensors J k) :
    reverseTensor (reverseTensor K)=K := by
  apply Subtype.ext
  funext t
  have e (u : J) : momentumSign u*momentumSign u=1 := by cases u <;> simp [momentumSign]
  change (slotWeight momentumSign t:ℂ)*((slotWeight momentumSign t:ℂ)*K.val t)=_
  rw [←mul_assoc,←Complex.ofReal_mul]
  simp [slotWeight,←prod_mul_distrib,e]

theorem reverse_energy_top (B : Matrix I I ℝ) (K : symmetricTensors J k) :
    energyTop B K.val ∘ Θ=energyTop B (reverseTensor K).val := by
  funext x
  have e (u : J) : energyChart B (Θ x) u=energyChart B x u*momentumSign u := by
    cases u <;> simp [energyChart,momentumReverse,momentumSign]
  simp only [Function.comp_apply,energyTop,reverseTensor,slotWeight,e,prod_mul_distrib,
    Complex.ofReal_mul,mul_assoc]

theorem reverse_grade {K : symmetricTensors J (k+1)} {f : Ph → ℂ}
    (hf : IsGibbsGrade B γ K.val f) : IsGibbsGrade B γ (reverseTensor K).val (f ∘ Θ) :=
  grade_involution (momentumReversalLinear n M)
    (show Function.Involutive Θ from by intro x; simp [momentumReverse])
    (momentumReverse_gibbs ν g ε) (reverse_energy_top B K) hf

include hν hg he in
theorem reverse_grade_map (O : symmetricTensors J (k+1) →ₗ[ℂ] (Ph → ℂ))
    (ho : ∀ K,IsGibbsGrade B γ K.val (O K)) (K : symmetricTensors J (k+1)) :
    O (reverseTensor K)=O K ∘ Θ :=
  gibbs_grade_unique hν hg he (ho _) (reverse_grade (ho K))

end
end SlabHeat3D
