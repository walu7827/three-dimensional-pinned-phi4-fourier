import SlabHeat3D.GradeBudget
import SlabHeat3D.ConstantGibbsGrade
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

private theorem cost_le {C : ℝ} (hc : 2*gradeExponent ν g≤C) :
    max 0 (degreeExponent ν g)≤C := by
  unfold gradeExponent at hc
  linarith [le_max_left (0:ℝ) (degreeExponent ν g)]

/-- R20 (173), first inequality in the R21 growing-degree range. -/
theorem orthogonal_degree_norm {b : ℕ} {C : ℝ} (hb : L+1≤b)
    (hc : 2*gradeExponent ν g≤C) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    (K : X → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t) :
    (∃! f,IsGibbsGrade U γ K f) ∧
    ∀ f,IsGibbsGrade U γ K f →
      Integrable (fun x => ‖(energyAppellTensor U γ K-f) x‖^2) γ ∧
      Real.sqrt (testPower ν g ε (energyAppellTensor U γ K-f))≤
        ε*Real.exp (C*((b:ℝ)+1)^4)*Real.sqrt ((∑ a,‖K a‖^2)/V) := by
  have c := cost_le hc
  refine ⟨exists_unique_gibbs_grade hν hg he hs hb c small K hk,fun f hf =>
    ⟨(gibbs_grade_power hν hg he hs hb c small K hk hf).1,?_⟩⟩
  exact (gibbs_grade_star_bound hν hg he hs hb c small K hk hf).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (grade_common_cost ν g hb hc).1 he) (Real.sqrt_nonneg _))

/-- R20 (173) and the lower-projection error in (174). The same
linear map represents all pairings at this degree. Its first-order
term here is still the unsimplified harmonic insertion of R21 step 3. -/
theorem orthogonal_degree_gram {b : ℕ} {C : ℝ} (hb : L+1≤b)
    (hc : 2*gradeExponent ν g≤C) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10) :
    let r := Real.exp (C*((b:ℝ)+1)^4)
    ∃ A : (X → ℂ) →ₗ[ℂ] (X → ℂ),
      (∀ K p t,A K (slotPerm p t)=A K t) ∧
      (∀ H K f g',IsGibbsGrade U γ H f → IsGibbsGrade U γ K g' →
        Integrable (fun x => conj (f x)*g' x) γ ∧
        (∫ x,conj (f x)*g' x ∂γ)=((L+1).factorial:ℂ)*∑ a,conj (H a)*A K a) ∧
      ∀ K,(∀ p t,K (slotPerm p t)=K t) →
        (∑ a,‖A K a-K a‖^2)≤(ε*r)^2*∑ a,‖K a‖^2 ∧
        (∑ a,‖A K a-K a-(ε:ℂ)*topFirstAction hν hg he hs K a‖^2)≤
          (ε^2*r)^2*∑ a,‖K a‖^2 := by
  have c := cost_le hc
  obtain ⟨B,right,_,bound⟩ := principal_gram_inverse (n:=n) (M:=M) hν hg he hs
    ((Nat.le_succ L).trans hb) c small
  refine ⟨projectedGram hν hg he hs B,projected_gram_symmetric hν hg he hs B,
    fun _ _ _ _ hf hk => gibbs_grade_pair hν hg he hs B right hf hk,fun K hk => ?_⟩
  obtain ⟨_,a,d⟩ := grade_common_cost ν g hb hc
  have nn : 0≤∑ t,‖K t‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · refine (projected_gram_difference hν hg he hs B bound
      (principal_gram_small hb c small he) K hk).trans ?_
    rw [mul_comm 2 ε,mul_assoc ε 2]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left a he) 2) nn
  · refine (projected_gram_taylor hν hg he hs B bound K hk).trans ?_
    rw [mul_comm 2 (ε^2),mul_assoc (ε^2) 2]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left d (sq_nonneg ε)) 2) nn

end
end SlabHeat3D
