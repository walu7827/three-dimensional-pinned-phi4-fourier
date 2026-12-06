import SlabHeat3D.CubicDirection
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)
local notation "C" => fun i : Site n M => ∫ x : Phase n M,(Prod.fst x i)^2 ∂gibbs n M ν g ε

include hν hg he
theorem cubic_derivative_mean (c z : Conf) :
    (∫ x,fderiv ℝ (cubicDirection c z) x (z,0) ∂G)=3*∑ i,z i^2*((C) i-c i) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  have t (i : I) : Integrable (fun x : Ph => x.1 i^2) G :=
    position_test_integrable hν hg he ((phase_position_temperate i).pow 2)
  have u (i : I) : Integrable (fun x : Ph => z i^2*(x.1 i^2-c i)) G :=
    ((t i).sub (integrable_const (c i))).const_mul _
  simp_rw [cubic_position_direction]
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => u i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,integral_sub (t i) (integrable_const _)]
  simp

/-- Test the true score against the linear term minus the cubic term.
The mixed products cancel before taking expectations. -/
theorem position_score_cancellation (c z : Conf) :
    (∫ x,linearPosition (hartreeMatrix ν g ε c *ᵥ z) x^2 ∂G)-
      (hartreeMatrix ν g ε c *ᵥ z) ⬝ᵥ z =
    ε^2*(∫ x,cubicDirection c z x^2 ∂G)-3*ε*∑ i,z i^2*((C) i-c i) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  let y := hartreeMatrix ν g ε c *ᵥ z
  have hl := linear_position_growth y
  have hw := cubic_direction_growth c z
  have ht : Function.HasTemperateGrowth (fun x => linearPosition y x-ε*cubicDirection c z x) :=
    hl.sub ((Function.HasTemperateGrowth.const ε).mul hw)
  have h := position_score_ibp hν hg he z ht
  have eq (x : Ph) : fderiv ℝ (energy ν g ε) x (z,0)*
      (linearPosition y x-ε*cubicDirection c z x)=
      linearPosition y x^2-ε^2*cubicDirection c z x^2 := by
    rw [true_direction_score ν g ε c]
    change (linearPosition y x+ε*cubicDirection c z x)*_= _
    ring
  have t : Integrable (fun x => linearPosition y x^2) G :=
    position_test_integrable hν hg he (hl.pow 2)
  have u : Integrable (fun x => cubicDirection c z x^2) G :=
    position_test_integrable hν hg he (hw.pow 2)
  have b := position_test_integrable hν hg he (phase_direction_temperate hw (z,0))
  simp_rw [eq,position_difference_direction hl hw,linear_position_direction] at h
  rw [integral_sub (integrable_const _) (b.const_mul ε),integral_const_mul,
    cubic_derivative_mean hν hg he,integral_sub t (u.const_mul (ε^2)),integral_const_mul] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  change (∫ x,linearPosition y x^2 ∂G)-y ⬝ᵥ z=_
  linarith only [h]

theorem position_score_bound (c z : Conf) (hc : ∀ i,0≤c i ∧ c i≤1/ν^2)
    (b : ℝ) (hb : ∀ i,|(C) i-c i|≤b) :
    |(∫ x,linearPosition (hartreeMatrix ν g ε c *ᵥ z) x^2 ∂G)-
      (hartreeMatrix ν g ε c *ᵥ z) ⬝ᵥ z|≤
    (24*ε^2/ν^6+3*ε*b)*(∑ i,z i^2) := by
  rw [position_score_cancellation hν hg he]
  have t : |∑ i,z i^2*((C) i-c i)|≤b*∑ i,z i^2 := by
    rw [mul_comm b,Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hb i) (sq_nonneg _)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ε),
    abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _)),abs_of_nonneg (show 0≤3*ε by positivity)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (cubic_direction_square hν hg he c z hc) (sq_nonneg ε))
    (mul_le_mul_of_nonneg_left t (by positivity : 0≤3*ε))).trans
  exact le_of_eq (by ring)


end
end SlabHeat3D
