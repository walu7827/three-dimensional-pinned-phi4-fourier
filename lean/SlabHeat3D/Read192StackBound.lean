import SlabHeat3D.Read192Stack
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "J" => SlabCoord S

variable {k : ℕ}
local notation "Rows" => Matrix S J ℝ
variable (sh : Fin 2 → Equiv.Perm (Site n M)) {e : MarkLayout (k+3) (k+1)} {r : Fin 2} {f : Fin (k+1)} {z : Fin (k+3)}
    (hm : (e (.inl r)).val<3) (hf : (e (.inr f)).val<3)
    (hz : z.val<3) (zm : z≠e (.inl r)) (zf : z≠e (.inr f))

include hm hf hz zm zf in
theorem rise_stack192 {t : ℝ} (ht : 0≤t) (c : Fin 2 → Bool) (X : ComplexSlots J (k+1)) :
    cLength (read193 sh U 0 e c (propagateSlots U t (rawRise U⁻¹ X)))≤
      cLength (mixedStack192 sh U e r f z X (freshMatrix192 U t (c r))
        (rowMatrix192 U t (c (r.succAbove 0)))) := by
  apply Real.sqrt_le_sqrt
  have b : cMass (read193 sh U 0 e c (propagateSlots U t (rawRise U⁻¹ X)))≤
      cMass (read193 sh U t e c (rawRise U⁻¹ X)) := by
    unfold cMass
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
      sum_comm (f:=fun v i => ‖read193 sh U t e c (rawRise U⁻¹ X) (v,i)‖^2)]
    simp_rw [timed_read_propagate193,add_zero]
    exact sum_le_sum fun i _ => propagate_contract p zero_le_one a s ht
      (fun v => read193 sh U t e c (rawRise U⁻¹ X) (v,i))
  apply b.trans_eq
  unfold cMass
  rw [Fintype.sum_prod_type,sum_place f,Fintype.sum_prod_type (α₁:=SlabCoord (Site n M))]
  simp_rw [Fintype.sum_prod_type (α₁:=Fin k → J) (α₂:=S)]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro w _
  apply sum_congr rfl; intro j _
  have eq := new_triple_read193 sh U 0 t (complexMomentumSlice X) hm hf hz zm zf c x w j
  simp only [propagate_zero,zero_add] at eq
  exact congrArg (fun y : ℂ => ‖y‖^2) eq

private theorem weighted192 {D E : ℝ} (hd : 0≤D) {F : Mat} {L : Rows}
    (b : ArrayOperatorBound F D) (l : ArrayOperatorBound L E)
    (i : S) (T : J → ℂ) :
    (∑ j,‖(F i (sh r j):ℂ)*(∑ y,(L (sh (r.succAbove 0) j) y:ℂ)*T y)‖^2)≤
      D^2*(E^2*∑ y,‖T y‖^2) := by
  have u := array_bound_complex l T
  rw [←Equiv.sum_comp (sh (r.succAbove 0)) (fun j => ‖∑ y,(L j y:ℂ)*T y‖^2)] at u
  apply le_trans _ (mul_le_mul_of_nonneg_left u (sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum; intro j _
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (entry192 hd b _ _) _) (sq_nonneg _)

include hm hf hz zm zf in
theorem stack_length192 {D E : ℝ} (hd : 0≤D) (he : 0≤E) (X : ComplexSlots J (k+1))
    {F : Mat} {L : Rows} (b : ArrayOperatorBound F D) (l : ArrayOperatorBound L E) :
    cLength (mixedStack192 sh U e r f z X F L)≤readingScale ν ^ 2*D*E*cLength X := by
  apply (sq_le_sq₀ (coeff_nonneg _) (mul_nonneg (by positivity) (coeff_nonneg _))).mp
  rw [c_length_sq,mul_pow,c_length_sq]
  have v := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun w _ =>
    weighted192 (r:=r) sh hd b l i (fun y => rest192 U e r f z X i y w)
  simp only [←mul_sum] at v
  refine (stack_front192 p a s sh X F L).trans ((mul_le_mul_of_nonneg_left v (sq_nonneg _)).trans ?_)
  have m := rest_mass192 p a s hm hf hz zm zf X
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m
    (sq_nonneg E)) (sq_nonneg D)) (sq_nonneg _)).trans_eq (by ring)

end
end SlabHeat3D.EulerSum
