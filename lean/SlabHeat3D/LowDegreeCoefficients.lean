import SlabHeat3D.GramRestriction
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
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth

local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((k:ℝ)+1)^2)

/-- All right hand sides of the normal equations for a normalized
degree k tensor, indexed by every lower degree through L. -/
def lowGramColumn (y : (Fin k → J) → ℂ) : symmetricDegrees J L :=
  ⟨fun a => ∑ d,(normalizedGram U γ a.2 d:ℂ)*y d, by
    letI := gibbs_probability (n:=n) (M:=M) hν hg he
    intro i p t
    simp only [normalized_gram_perm]⟩

local notation "F" => lowGramColumn (L:=L) hν hg he hs
local notation "G" => actualDegreeGram (n:=n) (M:=M) (L:=L) hν hg he hs

theorem low_gram_column_bound (hl : L<k) (y : (Fin k → J) → ℂ)
    (hy : ∀ p t,y (slotPerm p t)=y t) :
    (∑ a,‖(F y).val a‖^2)≤(ε*D)^2*∑ d,‖y d‖^2 := by
  have zero (a : T) : (∑ d,(normalizedGram U ρ a.2 d:ℂ)*y d)=0 := by
    have ne : a.1.val≠k := by have := a.1.isLt; omega
    apply Complex.ext
    · simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
        sub_zero,Complex.zero_re]
      exact normalized_harmonic_unequal hν hg he hs a.2 (fun d => (y d).re)
        (fun p t => congrArg Complex.re (hy p t)) ne
    · simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
        add_zero,Complex.zero_im]
      exact normalized_harmonic_unequal hν hg he hs a.2 (fun d => (y d).im)
        (fun p t => congrArg Complex.im (hy p t)) ne
  have e := gram_restrict_bound _ (degree_gram_difference (n:=n) (M:=M) (L:=k) hν hg he hs)
    (principalRows J hl.le) (topColumns J k) y
  change (∑ a : T,‖∑ d,((normalizedGram U γ a.2 d-normalizedGram U ρ a.2 d:ℝ):ℂ)*y d‖^2)
    ≤_ at e
  simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib,zero,sub_zero] at e
  exact e

/-- R21 §2 step 4, coefficient part of R20 (173). A single principal
inverse solves the simultaneous normal equations, uniformly in volume.
Taking k=L+1 includes every degree strictly below k. -/
theorem low_gram_coefficients {b : ℕ} {C : ℝ} (hl : L<k) (hb : k≤b)
    (hc : max 0 (degreeExponent ν g)≤C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    (y : (Fin k → J) → ℂ) (hy : ∀ p t,y (slotPerm p t)=y t) :
    ∃ z : symmetricDegrees J L,G z=F y ∧ (∀ w,G w=F y → w=z) ∧
      (∑ a,‖z.val a‖^2)≤(2*ε*D)^2*∑ d,‖y d‖^2 := by
  obtain ⟨B,right,left,bound⟩ := principal_gram_inverse (n:=n) (M:=M) hν hg he hs
    (hl.le.trans hb) hc small
  refine ⟨B (F y),right _,fun w hw => (left w).symm.trans (congrArg B hw),?_⟩
  refine (bound _).trans ?_
  have e := low_gram_column_bound hν hg he hs hl y hy
  exact (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)

end
end SlabHeat3D
