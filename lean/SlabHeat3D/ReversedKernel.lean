import SlabHeat3D.ForwardImage
import SlabHeat3D.GradeReversal
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

local notation "Z" => Site n M
local notation "E" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
variable (U : Matrix (Site n M) (Site n M) ℝ)
omit [NeZero M] in
private theorem drift_sign (hu : U.IsSymm) (a b : E) :
    momentumSign a*energyDriftMatrix U b a=momentumSign b*energyDriftMatrix U a b := by
  have e (i j : Z) : U j i=U i j := congrArg (fun V => V i j) hu
  cases a <;> cases b <;>
    simp [energyDriftMatrix,momentumSign,Matrix.fromBlocks,Matrix.diagonal,eq_comm]
  all_goals first | exact e _ _ | split <;> simp_all

private theorem signed_swap (hu : U.IsSymm) (x y : E → ℝ) :
    (∑ a,momentumSign a*((∑ b,energyDriftMatrix U b a*x b)*y a))=
      ∑ a,momentumSign a*(x a*(∑ b,energyDriftMatrix U b a*y b)) := by
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  linear_combination x a*y b*drift_sign U hu b a

/-- R6 before (44). Intertwine the two flows by the signs in the actual
energy drift. Keep the kernel index convention of coefficientEntry. -/
theorem reversed_kernel (hu : U.IsSymm) (t : ℝ) (i j : E) :
    momentumSign i*coefficientEntry U t i j=momentumSign j*coefficientEntry U t j i := by
  let f := fun s => ∑ a,momentumSign a*(coefficientEntry U (t-s) a i*coefficientEntry U s a j)
  have h (s : ℝ) : HasDerivAt f 0 s := by
    have d : HasDerivAt (fun r => t-r) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub t
    have z := HasDerivAt.fun_sum (u:=Finset.univ) (fun a _ =>
      ((((coefficient_entry_deriv U (t-s) a i).comp s d).mul
        (coefficient_entry_deriv U s a j))).const_mul (momentumSign a))
    apply z.congr_deriv
    simp only [Function.comp_apply,mul_neg,mul_one,neg_mul,mul_add,Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    rw [signed_swap U hu (fun a => coefficientEntry U (t-s) a i)
      (fun a => coefficientEntry U s a j),neg_add_cancel]
  have z := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  simpa only [f,sub_self,sub_zero,coefficient_entry_zero,ite_mul,mul_ite,one_mul,mul_one,
    zero_mul,mul_zero,sum_ite_eq',Finset.mem_univ,if_true] using z

end
end SlabHeat3D
