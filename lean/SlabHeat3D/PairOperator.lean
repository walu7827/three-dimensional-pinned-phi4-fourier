import SlabHeat3D.PhysicalGraphComparison
namespace SlabHeat3D.EulerSum
open Finset
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem real_form_op (A : I → I → ℝ) {C : ℝ} (cp : 0≤C)
    (h : ∀ x y : I → ℝ,|∑ i,x i*(∑ j,A i j*y j)|≤C*legLength x*legLength y) :
    ‖energyOp (fun i j => (A i j:ℂ))‖≤C := by
  have a : ArrayOperatorBound A C := by
    intro y
    let z := fun i => ∑ j,A i j*y j
    have t := h z y
    change |∑ i,z i*z i|≤_ at t
    simp only [←sq] at t
    change |legMass z|≤_ at t
    rw [abs_of_nonneg (leg_mass_nonneg _),←leg_length_sq] at t
    have q : legLength z≤C*legLength y := by
      rcases (show 0≤legLength z from Real.sqrt_nonneg _).eq_or_lt with e|e
      · exact e.ge.trans (mul_nonneg cp (Real.sqrt_nonneg _))
      · exact le_of_mul_le_mul_left (by nlinarith only [t]) e
    simpa only [mul_pow,leg_length_sq] using
      pow_le_pow_left₀ (show 0≤legLength z from Real.sqrt_nonneg _) q 2
  exact transpose_bound (A:=fun i j => (A j i:ℂ))
    (energy_op_bound _ cp (transpose_coeff_bound cp a))

theorem op_zero : ‖energyOp (fun _ _ : I => 0)‖≤0 := by
  apply energy_op_bound _ le_rfl
  intro v
  simp [cLength,cMass]

theorem op_conj {A : I → I → ℂ} {C : ℝ} (h : ‖energyOp A‖≤C) :
    ‖energyOp (fun i j => conj (A i j))‖≤C := by
  apply energy_op_bound _ ((norm_nonneg _).trans h)
  intro v
  have e (x : I → ℂ) : cLength (fun i => conj (x i))=cLength x := by
    simp [cLength,cMass]
  rw [←e]
  simpa only [map_sum,map_mul,starRingEnd_self_apply,e] using
    (energy_op_action A (fun i => conj (v i))).trans
      (mul_le_mul_of_nonneg_right h (coeff_nonneg _))

theorem op_add_bound {A B : I → I → ℂ} {C D : ℝ}
    (h : ‖energyOp A‖≤C) (k : ‖energyOp B‖≤D) :
    ‖energyOp (fun i j => A i j+B i j)‖≤C+D := by
  apply energy_op_bound _ (add_nonneg ((norm_nonneg _).trans h) ((norm_nonneg _).trans k))
  intro v
  simp only [add_mul,sum_add_distrib]
  exact (coeff_add _ _).trans (add_le_add
    ((energy_op_action A v).trans (mul_le_mul_of_nonneg_right h (coeff_nonneg _)))
    ((energy_op_action B v).trans (mul_le_mul_of_nonneg_right k (coeff_nonneg _))))

theorem op_product {A B : I → I → ℂ} {C D : ℝ}
    (h : ‖energyOp A‖≤C) (k : ‖energyOp B‖≤D) :
    ‖energyOp (fun i j => ∑ t,A i t*B t j)‖≤C*D := by
  have c := (norm_nonneg _).trans h
  apply energy_op_bound _ (mul_nonneg c ((norm_nonneg _).trans k))
  intro v
  have e (i) : (∑ j,(∑ t,A i t*B t j)*v j)=∑ t,A i t*(∑ j,B t j*v j) := by
    simp only [sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  simp_rw [e]
  rw [mul_assoc]
  exact ((energy_op_action A _).trans (mul_le_mul_of_nonneg_right h (coeff_nonneg _))).trans
    (mul_le_mul_of_nonneg_left
      ((energy_op_action B v).trans (mul_le_mul_of_nonneg_right k (coeff_nonneg _))) c)

theorem op_pair {L R A : I → I → ℂ} {C D K : ℝ}
    (l : ‖energyOp L‖≤C) (r : ‖energyOp R‖≤D) (a : ‖energyOp A‖≤K) :
    ‖energyOp (fun i j => ∑ y : I × I,(L i y.1*R j y.2)*A y.1 y.2)‖≤C*(K*D) := by
  have e (i j) : (∑ y : I × I,(L i y.1*R j y.2)*A y.1 y.2)=
      ∑ t,L i t*∑ u,A t u*R j u := by
    rw [Fintype.sum_prod_type]
    simp only [mul_sum]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  simp_rw [e]
  exact op_product l (op_product a (transpose_bound r))

end
end SlabHeat3D.EulerSum
