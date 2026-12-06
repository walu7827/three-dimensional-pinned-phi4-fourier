import SlabHeat3D.CoefficientKernel
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs


theorem tensor_entry_deriv (B : Mat) (a b : Fin k → J) (t : ℝ) :
    HasDerivAt (fun u => tensorEntry (coefficientEntry B u) a b)
      (∑ h,∑ r,energyDriftMatrix B r (a h)*
        tensorEntry (coefficientEntry B t) (Function.update a h r) b) t := by
  have e (h : Fin k) (r : J) :
      tensorEntry (coefficientEntry B t) (Function.update a h r) b=
        (∏ j ∈ univ.erase h,coefficientEntry B t (a j) (b j))*coefficientEntry B t r (b h) := by
    unfold tensorEntry
    rw [←prod_erase_mul _ _ (mem_univ h),Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  apply (HasDerivAt.fun_finset_prod (u:=univ)
    (fun i _ => coefficient_entry_deriv B t (a i) (b i))).congr_deriv
  apply sum_congr rfl; intro h _
  rw [smul_eq_mul,mul_sum]
  exact sum_congr rfl fun r _ => by rw [e]; ring

theorem propagate_deriv (B : Mat) (K : ComplexSlots J (k+1)) (t : ℝ) :
    HasDerivAt (fun u => propagateSlots B u K) (harmonicAction B (propagateSlots B t K)) t := by
  apply hasDerivAt_pi.mpr; intro a
  apply (HasDerivAt.fun_sum (u:=univ) (fun b _ =>
    (tensor_entry_deriv B a b t).ofReal_comp.mul_const (K b))).congr_deriv
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,harmonicAction,driftLeg,propagateSlots,
    mul_sum,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun h _ => sum_comm

def harmonicOperator (B : Mat) (k : ℕ) :
    ComplexSlots J (k+1) →L[ℝ] ComplexSlots J (k+1) :=
  LinearMap.toContinuousLinearMap {
    toFun := harmonicAction B
    map_add' := by
      intro a b; funext t
      simp only [harmonicAction,driftLeg,Pi.add_apply,mul_add,sum_add_distrib]
    map_smul' := by
      intro c a; funext t
      simp only [harmonicAction,driftLeg,Pi.smul_apply,RingHom.id_apply,Complex.real_smul,
        mul_left_comm _ (c:ℂ),mul_sum]
  }

/-- R20 (177): the labelled tensor product is exactly the exponential
of the same coefficient generator used in (175) and (176). -/
theorem propagate_exponential (B : Mat) (K : ComplexSlots J (k+1)) (T : ℝ) :
    propagateSlots B T K=NormedSpace.exp (T • harmonicOperator B k) K := by
  let A := harmonicOperator B k
  let w := fun s : ℝ => NormedSpace.exp ((T-s) • A) (propagateSlots B s K)
  have z (s : ℝ) : HasDerivAt w 0 s := by
    have ht : HasDerivAt (fun u : ℝ => T-u) (-1) s := by simpa using (hasDerivAt_id' s).const_sub T
    have d : HasDerivAt (fun u => propagateSlots B u K) (A (propagateSlots B s K)) s :=
      propagate_deriv B K s
    have a := ((hasDerivAt_exp_smul_const A (T-s)).scomp s ht).clm_apply d
    simpa [w,Function.comp_def,ContinuousLinearMap.mul_apply] using a
  have e := is_const_of_deriv_eq_zero (fun s => (z s).differentiableAt) (fun s => (z s).deriv) T 0
  unfold w at e
  have za : (0:ℝ) • A=0 := by ext x; simp
  rw [sub_self,za,NormedSpace.exp_zero,ContinuousLinearMap.one_apply,sub_zero,
    propagate_zero] at e
  exact e

end
end SlabHeat3D
