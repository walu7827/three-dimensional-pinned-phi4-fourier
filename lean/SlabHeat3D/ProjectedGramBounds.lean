import SlabHeat3D.TopGramEstimates
import SlabHeat3D.ProjectedGramPair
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

private theorem two_square_sums {Y : Type*} [Fintype Y] (f g : Y → ℂ) :
    (∑ a,‖f a-g a‖^2)≤2*(∑ a,‖f a‖^2)+2*∑ a,‖g a‖^2 := by
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro a _
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f a) (g a)) 2
  nlinarith [sq_nonneg (‖f a‖-‖g a‖)]

theorem projected_gram_difference (B : Z →ₗ[ℂ] Z)
    (bound : ∀ z,(∑ a,‖(B z).val a‖^2)≤4*∑ a,‖z.val a‖^2)
    (small : ε*E≤1/2) (K : X → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t) :
    (∑ a,‖projectedGram hν hg he hs B K a-K a‖^2)≤(2*ε*E)^2*∑ a,‖K a‖^2 := by
  let f := topGramRows hν hg he hs Q K
  let t := topGramRows hν hg he hs P (B (F K)).val
  change (∑ a,‖f a-t a-K a‖^2)≤_
  simp_rw [fun a => sub_right_comm (f a) (t a) (K a)]
  refine (two_square_sums (fun a => f a-K a) t).trans ?_
  have u := top_gram_difference hν hg he hs K hk
  have w := lower_projection_quadratic hν hg he hs B bound K hk
  have pos : 0≤ε*E := mul_nonneg he (Real.exp_pos _).le
  have a : 2*(ε*E)^2≤ε*E := by nlinarith
  have d := w.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a 2)
    (sum_nonneg (fun _ _ => sq_nonneg _)))
  unfold f t
  linarith

theorem projected_gram_taylor (B : Z →ₗ[ℂ] Z)
    (bound : ∀ z,(∑ a,‖(B z).val a‖^2)≤4*∑ a,‖z.val a‖^2)
    (K : X → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t) :
    (∑ a,‖projectedGram hν hg he hs B K a-K a-(ε:ℂ)*topFirstAction hν hg he hs K a‖^2)≤
      (2*ε^2*(E+2*E^2))^2*∑ a,‖K a‖^2 := by
  let f := topGramRows hν hg he hs Q K
  let t := topGramRows hν hg he hs P (B (F K)).val
  let r := fun a => (ε:ℂ)*topFirstAction hν hg he hs K a
  have e (a : X) : projectedGram hν hg he hs B K a-K a-r a=f a-K a-r a-t a := by
    change f a-t a-K a-r a=_
    ring
  change (∑ a,‖projectedGram hν hg he hs B K a-K a-r a‖^2)≤_
  simp_rw [e]
  refine (two_square_sums (fun a => f a-K a-r a) t).trans ?_
  have u := top_gram_taylor hν hg he hs K hk
  have w := lower_projection_quadratic hν hg he hs B bound K hk
  refine (add_le_add (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ)≤2))).trans ?_
  rw [←mul_assoc,←mul_assoc 2 ((2*(ε*E)^2)^2),←add_mul]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
  have ep : 0<E := Real.exp_pos _
  nlinarith [sq_nonneg (ε^2*E),sq_nonneg (ε^2*E^2),show 0≤ε^4*E^3 by positivity]

end
end SlabHeat3D
