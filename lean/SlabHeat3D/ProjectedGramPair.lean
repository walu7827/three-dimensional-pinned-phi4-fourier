import SlabHeat3D.ProjectedGramMap
import SlabHeat3D.GibbsGradePower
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

local notation "E" => Real.exp (chartExponent ν g (variationExponent ν g)*(((L+1:ℕ):ℝ)+1)^2)
local notation "V" => slabVolume n M

local notation "X" => Fin (L+1) → J
local notation "Z" => symmetricDegrees J L
local notation "P" => principalRows J (Nat.le_succ L)
local notation "Q" => topColumns J (L+1)
local notation "F" => lowGramColumn (n:=n) (M:=M) (L:=L) (k:=L+1) hν hg he hs
local notation "G" => actualDegreeGram (n:=n) (M:=M) (L:=L) hν hg he hs
local notation "ρ" => referenceGibbs U

theorem factorial_pair {Y : Type*} [Fintype Y] (A : ((Fin k → Y) → ℂ) →ₗ[ℂ] ((Fin k → Y) → ℂ))
    (H K : (Fin k → Y) → ℂ) :
    (∑ a,conj (factorialInput H a)*A (factorialInput K) a)=
      (k.factorial:ℂ)*∑ a,conj (H a)*A K a := by
  let r := Real.sqrt (k.factorial:ℝ)
  have e : (r:ℂ)*(r:ℂ)=(k.factorial:ℂ) := by
    rw [←Complex.ofReal_mul,←sq,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  rw [show factorialInput K=(r:ℂ) • K from rfl,map_smul,mul_sum]
  apply sum_congr rfl
  intro a _
  change conj ((r:ℂ)*H a)*((r:ℂ)*A K a)=_
  rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,e]

/-- R20 (173) with the paper's unnormalized leading coefficients.
Orthogonality removes the lower correction in the testing slot. -/
theorem gibbs_grade_pair (B : Z →ₗ[ℂ] Z) (right : ∀ x,G (B x)=x)
    {H K : X → ℂ} {f g' : Ph → ℂ} (hf : IsGibbsGrade U γ H f) (hk : IsGibbsGrade U γ K g') :
    Integrable (fun x => conj (f x)*g' x) γ ∧
    (∫ x,conj (f x)*g' x ∂γ)=
      ((L+1).factorial:ℂ)*∑ a,conj (H a)*projectedGram hν hg he hs B K a := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  have e := gibbs_grade_unique hν hg he hk (grade_by_inverse hν hg he hs B right K)
  have u := projected_row_pair hν hg he hs B (factorialInput H) (factorialInput K)
  dsimp only at u
  rw [factorial_input_evaluation,factorial_input_evaluation,←e,factorial_pair] at u
  have h : energyAppellTensor U γ H-f ∈ phasePolys n M L := by
    simpa only [sub_sub_sub_cancel_right] using (phasePolys n M L).sub_mem
      (appell_tensor_leading U γ H) hf.1
  have t := hk.2 h
  have z (x : Ph) : conj (f x)*g' x=conj (energyAppellTensor U γ H x)*g' x-
      conj ((energyAppellTensor U γ H-f) x)*g' x := by
    rw [Pi.sub_apply,map_sub,sub_mul,sub_sub_cancel]
  simp_rw [z]
  exact ⟨u.1.sub t.1,(integral_sub u.1 t.1).trans (by rw [u.2,t.2,sub_zero])⟩

end
end SlabHeat3D
