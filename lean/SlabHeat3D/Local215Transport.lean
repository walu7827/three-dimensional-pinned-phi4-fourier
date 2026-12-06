import SlabHeat3D.Local215Pair
import SlabHeat3D.AbsoluteRows
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "Mat" => Matrix I I ℝ
variable {k d : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm I
local notation "X" => ComplexSlots J k

theorem op215 {t L : ℝ} (tp : 0≤t) {A : G} (h : both215 distance215 t A L) : ‖A‖≤L := by
  have row (B : G) (b : rows215 distance215 t B L) (i : J) : (∑ j,|B i j|)≤L := by
    refine le_trans (sum_le_sum fun j _ => ?_) (b i)
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp_iff.mpr
      (mul_nonneg tp (slab_distance_nonneg _ _)))
  exact op192 h.1 (absolute_rows_operator A h.1 (row A h.2.1) (row Aᵀ h.2.2))

/-- Apply the two transformed rows first, then propagate only the d unmarked slots. -/
theorem transfer215 (A : G) (U : Mat) (h : ℝ) (σ : Sh) (c : Fin 2 → Bool)
    (e : MarkLayout k d) (x : X) :
    let f := fun r i j => ∑ y,readingRowAt U h (c r) (σ r i) y*A y j
    cLength (read193 σ U h e c (tensor214 A x))≤‖A‖^d*cLength (pair215 e x (f 0) (f 1)) := by
  intro f
  have w (i : I) (b : Fin 2 → J) :
      (f 0 i (b 0):ℂ)*f 1 i (b 1)=
        ∑ a,(readWeight193 σ U h c i a:ℂ)*(tensorEntry A a b:ℂ) := by
    rw [sum_two_coordinates]
    simp only [f,readWeight193,tensorEntry,Fin.prod_univ_two,Complex.ofReal_mul,
      Complex.ofReal_sum,Matrix.cons_val_zero,Matrix.cons_val_one,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl
  let y := pair215 e x (f 0) (f 1)
  have eq (v : Fin d → J) (i : I) :
      read193 σ U h e c (tensor214 A x) (v,i)=tensor214 A (fun u => y (u,i)) v := by
    have b (a : Fin 2 → J) : tensor214 A x (putMarks e a v)=
        ∑ u,∑ z,(tensorEntry A a z:ℂ)*(tensorEntry A v u:ℂ)*x (putMarks e z u) := by
      rw [tensor214,sum_marks e,sum_comm]
      simp only [tensor_marks,Complex.ofReal_mul]
    simp only [read193,b,y,pair215,w,mul_sum,sum_mul]
    rw [tensor214,sum_comm]
    apply sum_congr rfl; intro u _
    rw [sum_comm,mul_sum]
    apply sum_congr rfl; intro z _
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ac_rfl
  apply coeff_of_square (by positivity)
  unfold cMass
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rhs; rw [Fintype.sum_prod_type]
  rw [sum_comm,Finset.sum_comm
    (s:=univ) (t:=univ) (f:=fun v i => ‖pair215 e x (f 0) (f 1) (v,i)‖^2),mul_sum]
  apply sum_le_sum; intro i _
  simp_rw [eq]
  exact array_bound_complex (tensor_array_bound A (array192 (le_refl ‖A‖)) d) (fun u => y (u,i))

end
end SlabHeat3D.EulerSum
