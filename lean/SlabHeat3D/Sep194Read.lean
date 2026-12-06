import SlabHeat3D.Down195Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "R" => Matrix I J ℝ
local notation "X" => ComplexSlots J k
local notation "Sh" => Equiv.Perm I

/-- Two rows with a common free site. The shifts only reindex rows. -/
def test194 (e : MarkLayout k d) (A B : R) (u v : Sh) (K : X)
    (z : (Fin d → J) × I) :=
  ∑ x,(A (u z.2) x:ℂ)*∑ y,(B (v z.2) y:ℂ)*K (putMarks e ![x,y] z.1)

theorem physical194 (e : MarkLayout k d) (H : Mat) (b c : Bool) (u v : Sh) (K : X) :
    test194 e (rowMatrix192 H 0 b) (rowMatrix192 H 0 c) u v K=
      read193 ![u,v] H 0 e ![b,c] K := by
  funext z
  rw [read193,sum_two_coordinates]
  simp only [readWeight193,Fin.prod_univ_two,test194,rowMatrix192,mul_sum,mul_assoc,
    Matrix.cons_val_zero,Matrix.cons_val_one,Complex.ofReal_mul]

private theorem two194 {Z : Type} [Fintype Z] (f : (Fin 2 → Z) → ℝ) :
    ∑ t,f t=∑ x,∑ y,f ![x,y] := by
  have h := sum_two_coordinates (fun t => (f t:ℂ))
  exact_mod_cast h

theorem test_bound194 (e : MarkLayout k d) {A B : R} {c f : ℝ}
    (ha : ‖A‖≤c) (hb : ‖B‖≤f) (u v : Sh) (K : X) :
    cLength (test194 e A B u v K)≤c*f*cLength K := by
  have cp := (norm_nonneg _).trans ha
  have fp := (norm_nonneg _).trans hb
  apply (sq_le_sq₀ (coeff_nonneg _) (mul_nonneg (mul_nonneg cp fp) (coeff_nonneg _))).mp
  rw [mul_pow,mul_pow,c_length_sq,c_length_sq]
  unfold cMass
  rw [Fintype.sum_prod_type,sum_marks e,two194]
  simp_rw [sum_comm (s:=univ (α:=J)) (t:=univ (α:=Fin d → J))]
  rw [mul_sum]
  apply sum_le_sum; intro w _
  let T := fun x y => K (putMarks e ![x,y] w)
  let g := fun i x => ∑ y,(B (v i) y:ℂ)*T x y
  have h (i : I) : ‖test194 e A B u v K (w,i)‖^2≤c^2*∑ x,‖g i x‖^2 :=
    (single_le_sum (f:=fun j => ‖∑ x,(A j x:ℂ)*g i x‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ (u i))).trans
      (array_bound_complex (array192 ha) (g i))
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [←mul_sum,sum_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [mul_sum]
  apply sum_le_sum; intro x _
  unfold g
  rw [Equiv.sum_comp v (fun j => ‖∑ y,(B j y:ℂ)*T x y‖^2)]
  exact array_bound_complex (array192 hb) (T x)

theorem replace194 (e : MarkLayout k d) {A B C D : R} {c f r : ℝ}
    (ea : ‖A-C‖≤r) (eb : ‖B-D‖≤r) (hc : ‖C‖≤c) (hb : ‖B‖≤f)
    (u v : Sh) (K : X) :
    cLength (test194 e A B u v K)≤cLength (test194 e C D u v K)+
      (r*f+c*r)*cLength K := by
  have h : test194 e A B u v K=test194 e C D u v K+
      (test194 e (A-C) B u v K+test194 e C (B-D) u v K) := by
    funext z
    simp only [test194,Pi.add_apply,Matrix.sub_apply,Complex.ofReal_sub,sub_mul,
      sum_sub_distrib,mul_sub]
    abel
  rw [h,add_mul]
  exact (coeff_add _ _).trans (add_le_add le_rfl ((coeff_add _ _).trans
    (add_le_add (test_bound194 e ea hb u v K) (test_bound194 e hc eb u v K))))

end
end SlabHeat3D.EulerSum
