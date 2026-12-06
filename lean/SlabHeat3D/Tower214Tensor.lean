import SlabHeat3D.Tower214System
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ

variable {j : ℕ} (A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
local notation "F" => fun t : ℝ => NormedSpace.exp (t • A)

/-- Propagate every labelled slot by the same one-body matrix. -/
def tensor214 (L : G) (x : ComplexSlots J j) (a : Fin j → J) :=
  ∑ b,(tensorEntry L a b:ℂ)*x b

private theorem entry214 (a b : J) (t : ℝ) :
    HasDerivAt (fun r => F r a b) (∑ i,A a i * F t i b) t := by
  let e := (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap
  exact e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)

private theorem product214 (a b : Fin j → J) (t : ℝ) :
    HasDerivAt (fun u => tensorEntry (F u) a b)
      (∑ h,∑ r,A (a h) r * tensorEntry (F t) (Function.update a h r) b) t := by
  have e (h : Fin j) (r : J) :
      tensorEntry (F t) (Function.update a h r) b=
        (∏ i ∈ univ.erase h,F t (a i) (b i))*F t r (b h) := by
    unfold tensorEntry
    rw [←prod_erase_mul _ _ (mem_univ h),Function.update_self]
    congr 1
    exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  apply (HasDerivAt.fun_finset_prod (u:=univ) (fun i _ => entry214 A (a i) (b i) t)).congr_deriv
  apply sum_congr rfl; intro h _
  rw [smul_eq_mul,mul_sum]
  exact sum_congr rfl fun r _ => by rw [e]; ring

theorem tensor_derivative214 (x : ComplexSlots J (j+1)) (t : ℝ) :
    HasDerivAt (fun u => tensor214 (F u) x)
      (grade214 A j (tensor214 (F t) x)) t := by
  apply hasDerivAt_pi.mpr; intro a
  change HasDerivAt _ ((∑ h,leg194 A h (tensor214 (F t) x)) a) t
  apply (HasDerivAt.fun_sum (u:=univ) (fun b _ =>
    (product214 A a b t).ofReal_comp.mul_const (x b))).congr_deriv
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,Finset.sum_apply,leg194,tensor214,
    mul_sum,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun h _ => sum_comm

theorem tensor_zero214 (x : ComplexSlots J j) : tensor214 (F 0) x=x := by
  funext a
  have e (b : Fin j → J) : tensorEntry (1:G) a b=if b=a then 1 else 0 := by
    by_cases h : b=a
    · subst b; simp [tensorEntry]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact prod_eq_zero (mem_univ i) (by rw [Matrix.one_apply,if_neg (Ne.symm hi)])
  simp [tensor214,NormedSpace.exp_zero,e,apply_ite Complex.ofReal,ite_mul]

end
end SlabHeat3D.EulerSum
