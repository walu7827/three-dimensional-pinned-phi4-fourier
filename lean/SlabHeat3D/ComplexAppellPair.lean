import SlabHeat3D.AppellGradeIdentification
import SlabHeat3D.ClockPair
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

/-- Complex two-slot expectation, including rectangular restrictions.
Conjugation belongs to the testing slot. -/
theorem appell_combination_pair {X Z : Type*} [Fintype X] [Fintype Z]
    (p : X ↪ T) (q : Z ↪ T) (y : X → ℂ) (z : Z → ℂ) :
    Integrable (fun x => conj (appellCombination U γ p y x)*appellCombination U γ q z x) γ ∧
    (∫ x,conj (appellCombination U γ p y x)*appellCombination U γ q z x ∂γ)=
      ∑ a,conj (y a)*∑ d,(degreeGram U γ (p a) (q d):ℂ)*z d := by
  have r (a : X) := appell_combination_row hν hg he hs (p a) q z
  have e (x : Ph) : conj (appellCombination U γ p y x)*appellCombination U γ q z x=
      ∑ a,conj (y a)*((normalizedAppell U γ (p a) x:ℂ)*appellCombination U γ q z x) := by
    rw [appellCombination,map_sum,sum_mul]
    apply sum_congr rfl
    intro a _
    rw [map_mul,Complex.conj_ofReal,mul_comm _ (conj _),mul_assoc]
  simp_rw [e]
  have hi (a : X) := (r a).1.const_mul (conj (y a))
  refine ⟨integrable_finset_sum univ (fun a _ => hi a),?_⟩
  refine (integral_finset_sum univ (fun a _ => hi a)).trans ?_
  apply sum_congr rfl
  intro a _
  rw [integral_const_mul,(r a).2]

theorem gram_pair_near_identity {X : Type*} [Fintype X] (z w : X → ℂ)
    (he : (∑ a,‖w a-z a‖^2)≤∑ a,‖z a‖^2) :
    ‖∑ a,conj (z a)*w a‖≤2*∑ a,‖z a‖^2 := by
  refine (norm_sum_le _ _).trans ?_
  have t : (∑ a,‖conj (z a)*w a‖)≤
      ∑ a,(3*‖z a‖^2+‖w a-z a‖^2)/2 := by
    apply sum_le_sum
    intro a _
    rw [norm_mul,RCLike.norm_conj]
    have h : ‖w a‖≤‖w a-z a‖+‖z a‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w a-z a) (z a)
    nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg (z a)),sq_nonneg (‖z a‖-‖w a-z a‖)]
  rw [←sum_div,sum_add_distrib,←mul_sum] at t
  linarith

theorem lower_evaluation_square (small : ε*D≤1/2) (z : symmetricDegrees J L) :
    Integrable (fun x => ‖lowerEvaluation U γ z.val x‖^2) γ ∧
    (∫ x,‖lowerEvaluation U γ z.val x‖^2 ∂γ)≤2*∑ a,‖z.val a‖^2 := by
  let w := fun a : T => ∑ d,(degreeGram U γ a d:ℂ)*z.val d
  have pert := array_bound_complex (degree_gram_difference (L:=L) hν hg he hs) z.val
  simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib,
    harmonic_degree_identity hν hg he hs z.val z.property] at pert
  have le : (ε*D)^2≤1 := by
    exact (pow_le_pow_left₀ (mul_nonneg he (Real.exp_pos _).le) small 2).trans (by norm_num)
  have h := gram_pair_near_identity z.val w (pert.trans
    (mul_le_of_le_one_left (sum_nonneg (fun _ _ => sq_nonneg _)) le))
  have p := appell_combination_pair hν hg he hs (Function.Embedding.refl T)
    (Function.Embedding.refl T) z.val z.val
  obtain ⟨hi,e⟩ := complex_square_real p.1
  refine ⟨hi,?_⟩
  change ‖∑ a,conj (z.val a)*∑ d,(degreeGram U γ a d:ℂ)*z.val d‖≤_ at h
  have eq : ((∫ x,‖lowerEvaluation U γ z.val x‖^2 ∂γ:ℝ):ℂ)=
      ∑ a,conj (z.val a)*∑ d,(degreeGram U γ a d:ℂ)*z.val d := e.symm.trans p.2
  rw [←eq,Complex.norm_real,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

end
end SlabHeat3D
