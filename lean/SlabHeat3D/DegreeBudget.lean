import SlabHeat3D.DegreeDerivatives
import SlabHeat3D.DegreeEvaluation
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
local notation "J" => SlabCoord (Site n M)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "μ" => staticLaw ν g ε v h
local notation "I" => Site n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H" => physicalHartree n M hν hg he hs
variable {k l L : ℕ}
local notation "ρ" => referenceGibbs U
local notation "γ" => gibbs n M ν g ε
local notation "T" => DegreeIndex J L
local notation "R" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)

/-- R21 §2 step 3 uses a single constant for the Gram, its linear
coefficient, and the remainder after removing the coupling squared. -/
def degreeExponent (ν g : ℝ) :=
  max (chartExponent ν g (rawGramExponent ν g)) (chartExponent ν g (variationExponent ν g))

include hh in
theorem degree_gram_budget (hp : 0<ε) :
    let D := Real.exp (degreeExponent ν g*((L:ℝ)+1)^2)
    ArrayOperatorBound (degreeGram (L:=L) U μ) D ∧
    ArrayOperatorBound (degreeFirst (L:=L) U v ρ) D ∧
    ArrayOperatorBound (fun a d : T =>
      (degreeGram U γ a d-degreeGram U ρ a d-ε*degreeFirst U v ρ a d)/ε^2) D := by
  have a := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_max_left (chartExponent ν g (rawGramExponent ν g))
      (chartExponent ν g (variationExponent ν g))) (sq_nonneg ((L:ℝ)+1)))
  have b := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_max_right (chartExponent ν g (rawGramExponent ν g))
      (chartExponent ν g (variationExponent ν g))) (sq_nonneg ((L:ℝ)+1)))
  exact ⟨array_bound_mono (degree_gram_bound hν hg he hs hh) (Real.exp_pos _).le a,
    array_bound_mono (degree_first_bound hν hg he hs hp) (Real.exp_pos _).le b,
    array_bound_mono (degree_gram_scaled_remainder hν hg he hs hp) (Real.exp_pos _).le b⟩

/-- R20 allows verification on real coefficients. The same operator
bound acts on complex arrays in the usual Hermitian norm. -/
theorem array_bound_complex {X Y : Type*} [Fintype X] [Fintype Y]
    {A : X → Y → ℝ} {D : ℝ} (a : ArrayOperatorBound A D) (z : Y → ℂ) :
    (∑ i,‖∑ j,(A i j:ℂ)*z j‖^2)≤D^2*∑ j,‖z j‖^2 := by
  have e (w : ℂ) : ‖w‖^2=w.re^2+w.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,pow_two,pow_two]
  simp only [e,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero,Finset.sum_add_distrib,mul_add]
  exact add_le_add (a (fun j => (z j).re)) (a (fun j => (z j).im))

end
end SlabHeat3D
