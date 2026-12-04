import SlabHeat3D.ComplexAppellPair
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

/-- The top rows of the full normalized Gram, restricted to the
specified columns. -/
def topGramRows {Y : Type*} [Fintype Y] (q : Y ↪ DegreeIndex J (L+1)) :
    (Y → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun y a := ∑ d,(degreeGram U γ (Q a) (q d):ℂ)*y d
  map_add' := by intros; funext a; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro c y
    funext a
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

def lowerGramRows : (X → ℂ) →ₗ[ℂ] Z where
  toFun := F
  map_add' := by
    intro x y
    apply Subtype.ext
    funext a
    simp [lowGramColumn,mul_add,sum_add_distrib]
  map_smul' := by
    intro c y
    apply Subtype.ext
    funext a
    change (∑ d,(normalizedGram U γ a.2 d:ℂ)*(c*y d))=c*∑ d,(normalizedGram U γ a.2 d:ℂ)*y d
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

/-- R20 (173). Subtract the single projection onto *all* lower degrees.
B denotes the inverse on the symmetric lower space. -/
def projectedGram (B : Z →ₗ[ℂ] Z) : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
  topGramRows hν hg he hs Q -
    (topGramRows hν hg he hs P).comp
      ((symmetricDegrees J L).subtype.comp (B.comp (lowerGramRows hν hg he hs)))

theorem projected_gram_symmetric (B : Z →ₗ[ℂ] Z) (K : X → ℂ)
    (p : Equiv.Perm (Fin (L+1))) (a : X) :
    projectedGram hν hg he hs B K (slotPerm p a)=projectedGram hν hg he hs B K a := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  change (∑ d,(normalizedGram U γ (slotPerm p a) d:ℂ)*K d)-
    (∑ d : T,(normalizedGram U γ (slotPerm p a) d.2:ℂ)*(B (F K)).val d)=
    (∑ d,(normalizedGram U γ a d:ℂ)*K d)-
    (∑ d : T,(normalizedGram U γ a d.2:ℂ)*(B (F K)).val d)
  simp only [normalized_gram_perm]

theorem grade_by_inverse (B : Z →ₗ[ℂ] Z) (right : ∀ x,G (B x)=x)
    (K : X → ℂ) :
    IsGibbsGrade U γ K (energyAppellTensor U γ K-lowerEvaluation U γ
      (B (F (factorialInput K))).val) := by
  apply appell_residual_grade
  rw [low_appell_normal_equations]
  exact right _

theorem projected_row_pair (B : Z →ₗ[ℂ] Z) (y w : X → ℂ) :
    let f := appellCombination U γ Q w-lowerEvaluation U γ (B (F w)).val
    Integrable (fun x => conj (appellCombination U γ Q y x)*f x) γ ∧
    (∫ x,conj (appellCombination U γ Q y x)*f x ∂γ)=
      ∑ a,conj (y a)*projectedGram hν hg he hs B w a := by
  have u := appell_combination_pair hν hg he hs Q Q y w
  have t := appell_combination_pair hν hg he hs Q P y (B (F w)).val
  dsimp only [Pi.sub_apply]
  simp only [mul_sub]
  refine ⟨u.1.sub t.1,(integral_sub u.1 t.1).trans ?_⟩
  rw [u.2,t.2,←sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [←mul_sub]
  rfl

end
end SlabHeat3D
