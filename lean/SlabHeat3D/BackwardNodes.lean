import SlabHeat3D.SlabPositionDecay
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix Set

/-- R10 (83). Extract the linear coefficient at the thirteen nodes
0,...,12. The matrix and its inverse are independent of time and slab. -/
def backwardNodes := vandermonde (fun i : Fin 13 => (i.val : ℝ))

def nodeCost := ∑ i,|backwardNodes⁻¹ 1 i|

theorem node_cost_nonneg : 0≤nodeCost := sum_nonneg fun _ _ => abs_nonneg _

theorem backward_linear_bound (v : Fin 13 → ℝ) {D : ℝ}
    (h : ∀ i,|(backwardNodes *ᵥ v) i|≤D) : |v 1|≤nodeCost*D := by
  have det : IsUnit backwardNodes.det := by
    apply isUnit_iff_ne_zero.mpr
    apply det_vandermonde_ne_zero_iff.mpr
    intro i j e
    exact Fin.ext (Nat.cast_injective (R:=ℝ) e)
  have eq : backwardNodes⁻¹ *ᵥ (backwardNodes *ᵥ v)=v := by
    rw [mulVec_mulVec,nonsing_inv_mul _ det,one_mulVec]
  rw [←congrFun eq 1,nodeCost,sum_mul]
  change |∑ i,backwardNodes⁻¹ 1 i*(backwardNodes *ᵥ v) i|≤_
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum; intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

def nodeTaylor (f : ℝ → ℝ) (h : ℝ) (j : Fin 13) :=
  (j.val.factorial:ℝ)⁻¹*h^j.val*iteratedDerivWithin j.val f (Icc 0 (12*h)) 0

theorem node_taylor_value (f : ℝ → ℝ) (h : ℝ) (i : Fin 13) :
    (backwardNodes *ᵥ nodeTaylor f h) i=taylorWithinEval f 12 (Icc 0 (12*h)) 0 (i.val*h) := by
  rw [taylor_within_apply,←Fin.sum_univ_eq_sum_range]
  unfold Matrix.mulVec dotProduct
  apply sum_congr rfl; intro j _
  simp only [backwardNodes,vandermonde_apply,nodeTaylor,sub_zero,smul_eq_mul,mul_pow]
  ring

theorem node_linear_value {f : ℝ → ℝ} (hf : ContDiff ℝ 13 f) {h : ℝ} (hh : 0<h) :
    nodeTaylor f h 1=h*deriv f 0 := by
  have p : 0<12*h := by positivity
  have d : ContDiffAt ℝ (↑(1:ℕ)) f 0 := (hf.of_le (by norm_num)).contDiffAt
  change (Nat.factorial 1:ℝ)⁻¹*h^1*iteratedDerivWithin 1 f (Icc 0 (12*h)) 0=_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc p) d (left_mem_Icc.mpr p.le),
    iteratedDeriv_one]
  simp
end
end SlabHeat3D
