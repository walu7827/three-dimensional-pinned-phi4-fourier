import SlabHeat3D.ReturnFrame
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {X : Type*} [Fintype X]

/-- Take the common position covariance in maximum norm and the two
remaining factors in square sum. Used once in each orientation. -/
theorem return_three_sum {h a b : X → ℂ} {D K L : ℝ} (p : 0≤D) (q : 0≤K)
    (d : ∀ i,‖h i‖≤D) (u : cLength a≤K) (v : cLength b≤L) :
    (∑ i,‖h i*a i*b i‖)≤D*(K*L) := by
  simp only [norm_mul,mul_assoc]
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (d i)
    (mul_nonneg (norm_nonneg (a i)) (norm_nonneg (b i))))).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
    (mul_le_mul u v (coeff_nonneg _) q)) p

theorem return_schur {A : X → X → ℂ} {D : ℝ} (p : 0≤D)
    (r : ∀ i,(∑ j,‖A i j‖)≤D) (c : ∀ j,(∑ i,‖A i j‖)≤D) : PairBound A D := by
  intro x y
  let v := fun i => ∑ j,‖A i j‖*‖y j‖
  have b : legLength v≤D*cLength y := by
    have g := absolute_rows_operator (fun i j => ‖A i j‖) p
      (by simpa only [abs_norm] using r) (by simpa only [abs_norm] using c) (fun j => ‖y j‖)
    simpa only [legLength,legMass,v,cLength,cMass,Real.sqrt_mul (sq_nonneg D),Real.sqrt_sq p]
      using Real.sqrt_le_sqrt g
  have e : cPair A x y=∑ i,x i*(∑ j,A i j*y j) := by simp only [cPair,mul_sum,mul_assoc]
  rw [e]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => ?_)).trans
    ((Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖x i‖) v).trans
      ((mul_le_mul_of_nonneg_left b (coeff_nonneg x)).trans_eq (by ring))))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [norm_mul,v] using norm_sum_le univ (fun j => A i j*y j)) (norm_nonneg _)

theorem return_three_bound {H A B : X → X → ℂ} {D K L : ℝ}
    (p : 0≤D) (q : 0≤K) (s : 0≤L) (h : ∀ i j,‖H i j‖≤D)
    (a : ReturnFrame A K) (b : ReturnFrame B L) :
    PairBound (fun i j => H i j*A i j*B i j) (D*(K*L)) :=
  return_schur (by positivity)
    (fun i => return_three_sum p q (h i) (return_frame_column (return_frame_flip q a) i)
      (return_frame_column (return_frame_flip s b) i))
    (fun j => return_three_sum p q (fun i => h i j) (return_frame_column a j)
      (return_frame_column b j))

end
end SlabHeat3D
