import SlabHeat3D.ProjectedGramMap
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

theorem harmonic_top_row (K : X → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t) (a : X) :
    (∑ d,(degreeGram U ρ (Q a) (Q d):ℂ)*K d)=K a := by
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact normalized_harmonic_row hν hg he hs a (fun d => (K d).re)
      (fun p t => congrArg Complex.re (hk p t))
  · simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact normalized_harmonic_row hν hg he hs a (fun d => (K d).im)
      (fun p t => congrArg Complex.im (hk p t))

theorem harmonic_lower_to_top (z : Z) (a : X) :
    (∑ d : T,(degreeGram U ρ (Q a) (P d):ℂ)*z.val d)=0 := by
  rw [Fintype.sum_sigma]
  apply sum_eq_zero
  intro i _
  have ne : L+1≠i.val := ne_of_gt i.isLt
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.zero_re]
    exact normalized_harmonic_unequal hν hg he hs a (fun d => (z.val ⟨i,d⟩).re)
      (fun p t => congrArg Complex.re (z.property i p t)) ne
  · simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.zero_im]
    exact normalized_harmonic_unequal hν hg he hs a (fun d => (z.val ⟨i,d⟩).im)
      (fun p t => congrArg Complex.im (z.property i p t)) ne

theorem top_gram_difference (K : X → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t) :
    (∑ a,‖topGramRows hν hg he hs Q K a-K a‖^2)≤(ε*E)^2*∑ a,‖K a‖^2 := by
  have e := gram_restrict_bound _ (degree_gram_difference hν hg he hs) Q Q K
  simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib,harmonic_top_row hν hg he hs K hk] at e
  exact e

/-- R20 below (174). Both off-diagonal blocks vanish at the harmonic
endpoint, so their product through the full inverse costs two powers. -/
theorem lower_projection_quadratic (B : Z →ₗ[ℂ] Z)
    (bound : ∀ z,(∑ a,‖(B z).val a‖^2)≤4*∑ a,‖z.val a‖^2)
    (K : X → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t) :
    (∑ a,‖topGramRows hν hg he hs P (B (F K)).val a‖^2)≤
      (2*(ε*E)^2)^2*∑ a,‖K a‖^2 := by
  have e := gram_restrict_bound _ (degree_gram_difference hν hg he hs) Q P (B (F K)).val
  simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib,harmonic_lower_to_top,sub_zero] at e
  have c := low_gram_column_bound hν hg he hs (Nat.lt_succ_self L) K hk
  have d := (bound (F K)).trans (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ)≤4))
  exact (e.trans (mul_le_mul_of_nonneg_left d (sq_nonneg _))).trans_eq (by ring)

def topFirstAction (K : X → ℂ) (a : X) :=
  ∑ d,(degreeFirst U (hartreeProfile n M hν hg he hs) ρ (Q a) (Q d):ℂ)*K d

theorem top_gram_taylor (K : X → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t) :
    (∑ a,‖topGramRows hν hg he hs Q K a-K a-(ε:ℂ)*topFirstAction hν hg he hs K a‖^2)≤
      (ε^2*E)^2*∑ a,‖K a‖^2 := by
  have e := gram_restrict_bound _ (degree_gram_taylor hν hg he hs) Q Q K
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,sub_mul,sum_sub_distrib,
    harmonic_top_row hν hg he hs K hk,mul_assoc,←mul_sum] at e
  exact e

end
end SlabHeat3D
