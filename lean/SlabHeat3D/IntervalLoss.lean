import SlabHeat3D.StatePairLoss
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
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "A" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "K" => physicalHartree n M hν unitSpring he hs

theorem slab_pair_loss (x : E → ℂ) (i : E) (t : ℝ) :
    HasDerivAt (fun r => slabAdjoint A r (slabEvolution A r x) i)
      (-2*(faceIntegrand A x false (fun _ => 1) t i+
        faceIntegrand A x true (fun _ => 1) t i)) t := by
  have d := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ =>
    (entry_pair_loss hν he hs i j t).const_mul (x j))
  have e (r : ℝ) :
      slabAdjoint A r (slabEvolution A r x) i=
        ∑ j,x j*∑ a,(coefficientEntry A r j a:ℂ)*(coefficientEntry A r i a:ℂ) := by
    simp only [slabAdjoint,slabEvolution,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  simp_rw [e]
  apply d.congr_deriv
  simp only [mul_left_comm (x _) (-2),←mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  simp only [faceIntegrand,one_mul,faceSignal,slabEvolution,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro p _ <;>
    apply sum_congr rfl <;> intro j _ <;> ring

/-- R6 (44), as a vector identity on the original complex slab. -/
theorem both_read_interval (x : E → ℂ) {a b : ℝ} (hab : a≤b) :
    bothRead A x (fun _ => 1) (Set.Icc a b)=(1/2:ℂ) •
      (slabAdjoint A a (slabEvolution A a x)-slabAdjoint A b (slabEvolution A b x)) := by
  funext i
  have c (v : Bool) := face_integrand_cont A x v (φ:=fun _ => 1) continuous_const i
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=a) (b:=b) (fun t _ => slab_pair_loss hν he hs x i t)
    ((continuous_const.mul ((c false).add (c true))).intervalIntegrable a b (μ:=volume))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((c false).intervalIntegrable _ _) ((c true).intervalIntegrable _ _)] at e
  simp only [bothRead,Pi.add_apply,faceAction,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le hab,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  linear_combination -e/2

end
end SlabHeat3D
