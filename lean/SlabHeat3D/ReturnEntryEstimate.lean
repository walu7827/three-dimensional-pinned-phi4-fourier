import SlabHeat3D.SingleLegFrame
namespace SlabHeat3D
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I : Type*} [Fintype I]

/-- The sums of squared entries in each row and column control the
three-coincident-position term without an extra site count. -/
theorem squared_entry_pair (H : I → I → ℝ) (u v : I → ℝ) {L : ℝ} (hL : 0≤L)
    (hr : ∀ i,legMass (H i)≤L^2) (hc : ∀ j,legMass (fun i => H i j)≤L^2) :
    (∑ i,∑ j,H i j^2*u i*v j)≤L^2*legLength u*legLength v := by
  let f := fun p : I×I => H p.1 p.2*u p.1
  let g := fun p : I×I => H p.1 p.2*v p.2
  have hf : legMass f≤L^2*legMass u := by
    simp only [legMass,f,Fintype.sum_prod_type,mul_pow,←Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _; exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have hg : legMass g≤L^2*legMass v := by
    unfold legMass; rw [Fintype.sum_prod_type_right,Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _; simp only [g,mul_pow,←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)
  have e : (∑ i,∑ j,H i j^2*u i*v j)=f ⬝ᵥ g := by
    simp only [dotProduct,Fintype.sum_prod_type,f,g]; iterate 2 apply Finset.sum_congr rfl; intro _ _
    ring
  rw [e]
  calc
    _ ≤ legLength f*legLength g := (le_abs_self _).trans (abs_leg_dot_le _ _)
    _ ≤ (L*legLength u)*(L*legLength v) :=
      mul_le_mul (leg_length_bound hL hf) (leg_length_bound hL hg) (Real.sqrt_nonneg _) (mul_nonneg hL (Real.sqrt_nonneg _))
    _ = _ := by ring

/-- Direct and exchanged contractions remain separate until the absolute
value. One copy of the largest position covariance is retained. -/
theorem return_entry_estimate (H P Q Z : I → I → ℝ) (u v : I → ℝ) {L m A B : ℝ}
    (hL : 0≤L) (hm : 0≤m) (hA : 0≤A)
    (hmax : ∀ i j,|H i j|≤m) (hentry : ∀ i j,|H i j|≤L)
    (hr : ∀ i,legMass (H i)≤L^2) (hc : ∀ j,legMass (fun i => H i j)≤L^2)
    (hz : ∀ i j,|Z i j|≤u i*v j) (hu : legLength u≤A) (hv : legLength v≤B)
    (hpq : legLength (fun p : I×I => P p.1 p.2)*legLength (fun p : I×I => Q p.1 p.2)≤L*A*B) :
    |∑ i,∑ j,(H i j^3*Z i j+3*H i j^2*P i j*Q i j)|≤4*m*L^2*A*B := by
  let c := fun i j => H i j^3*Z i j
  let d := fun i j => H i j^2*P i j*Q i j
  have split : (∑ i,∑ j,(H i j^3*Z i j+3*H i j^2*P i j*Q i j))=
      (∑ i,∑ j,c i j)+3*(∑ i,∑ j,d i j) := by
    simp only [c,d,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
  have ab (f : I → I → ℝ) : |∑ i,∑ j,f i j|≤∑ i,∑ j,|f i j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
  have direct (i j) : |c i j|≤m*(H i j^2*u i*v j) := by
    rw [show c i j=(H i j^2*H i j)*Z i j by dsimp [c]; ring,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ H i j^2*m*(u i*v j) := mul_le_mul (mul_le_mul_of_nonneg_left (hmax i j) (sq_nonneg _)) (hz i j)
        (abs_nonneg _) (mul_nonneg (sq_nonneg _) hm)
      _ = _ := by ring
  have bd : |∑ i,∑ j,c i j|≤m*(L^2*A*B) := by
    apply (ab c).trans; apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => direct i j))).trans
    simp only [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hm
    apply (squared_entry_pair H u v hL hr hc).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) hv (Real.sqrt_nonneg _) (mul_nonneg (sq_nonneg _) hA)
  have cross (i j) : |d i j|≤(m*L)*(|P i j| * |Q i j|) := by
    simp only [d,abs_mul,abs_pow]
    rw [mul_assoc,pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hmax i j) (hentry i j) (abs_nonneg _) hm) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have sumPQ : (∑ i,∑ j,|P i j| * |Q i j|)≤L*A*B := by
    apply le_trans _ hpq
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p : I×I => |P p.1 p.2|) (fun p : I×I => |Q p.1 p.2|)
    simpa only [legLength,legMass,Fintype.sum_prod_type,sq_abs] using h
  have bx : |∑ i,∑ j,d i j|≤(m*L)*(L*A*B) := by
    apply (ab d).trans; apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => cross i j))).trans
    simp only [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left sumPQ (mul_nonneg hm hL)
  rw [split]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
  apply (add_le_add bd (mul_le_mul_of_nonneg_left bx (by norm_num : (0:ℝ)≤3))).trans_eq
  ring

end
end SlabHeat3D
