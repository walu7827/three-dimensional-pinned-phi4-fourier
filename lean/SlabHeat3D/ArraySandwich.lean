import SlabHeat3D.TensorArrayBound
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

def arrayCompose (A : X → Y → ℝ) (B : Y → Z → ℝ) (i : X) (j : Z) :=
  ∑ b,A i b*B b j

theorem array_compose_bound {A : X → Y → ℝ} {B : Y → Z → ℝ} {D E : ℝ}
    (ha : ArrayOperatorBound A D) (hb : ArrayOperatorBound B E) :
    ArrayOperatorBound (arrayCompose A B) (D*E) := by
  intro x
  have e (i : X) : (∑ j,arrayCompose A B i j*x j)=∑ b,A i b*∑ j,B b j*x j := by
    simp only [arrayCompose,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  simp_rw [e]
  rw [mul_pow,mul_assoc]
  exact (ha (fun b => ∑ j,B b j*x j)).trans (mul_le_mul_of_nonneg_left (hb x) (sq_nonneg _))

theorem array_bound_mono {A : X → Y → ℝ} {D E : ℝ}
    (a : ArrayOperatorBound A D) (hd : 0≤D) (le : D≤E) : ArrayOperatorBound A E :=
  fun x => (a x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd le _) (by positivity))

def arraySandwich (P : X → X → ℝ) (Q : Y → Y → ℝ) (A : X → Y → ℝ) (i : X) (j : Y) :=
  ∑ b,∑ d,P i b*Q j d*A b d

theorem array_sandwich_bound {P : X → X → ℝ} {Q : Y → Y → ℝ} {A : X → Y → ℝ}
    {D E R : ℝ} (p : ArrayOperatorBound P D) (q : ArrayOperatorBound (fun i j => Q j i) E)
    (a : ArrayOperatorBound A R) : ArrayOperatorBound (arraySandwich P Q A) (D*(R*E)) := by
  have e : arraySandwich P Q A=arrayCompose P (arrayCompose A (fun i j => Q j i)) := by
    funext i j
    simp only [arraySandwich,arrayCompose,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [e]
  exact array_compose_bound p (array_compose_bound a q)

theorem array_sandwich_sub (P : X → X → ℝ) (Q : Y → Y → ℝ) (A B : X → Y → ℝ) :
    arraySandwich P Q (fun i j => A i j-B i j)=
      fun i j => arraySandwich P Q A i j-arraySandwich P Q B i j := by
  funext i j
  simp only [arraySandwich,mul_sub,Finset.sum_sub_distrib]

theorem array_sandwich_scale (P : X → X → ℝ) (Q : Y → Y → ℝ) (A : X → Y → ℝ) (c : ℝ) :
    arraySandwich P Q (fun i j => c*A i j)=fun i j => c*arraySandwich P Q A i j := by
  funext i j
  simp only [arraySandwich,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

end
end SlabHeat3D
