import SlabHeat3D.SlabPaths

namespace SlabHeat3D
open Finset Matrix Filter
open scoped Matrix Real Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Conf" => Field n M

private theorem geometric_cost {t : ℝ} (ht : 0<t) :
    (1-Real.exp (-t))⁻¹≤1+1/t := by
  have e := Real.add_one_le_exp t
  have a : 1<Real.exp t := by linarith
  rw [Real.exp_neg,show 1-(Real.exp t)⁻¹=(Real.exp t-1)/Real.exp t by field_simp,inv_div]
  rw [div_le_iff₀ (by linarith : 0<Real.exp t-1)]
  field_simp
  linarith

/-- Any injectively represented set of signed displacements costs at
most two geometric tails. This also covers a half-period tie. -/
theorem displacement_sum {β : Type*} [Fintype β] (z : β → ℤ) (hz : Function.Injective z)
    {t : ℝ} (ht : 0<t) :
    (∑ j,Real.exp (-t*(z j).natAbs))≤2*(1+1/t) := by
  let q := Real.exp (-t)
  have hq : 0<q := Real.exp_pos _
  have lq : q<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have a := hasSum_geometric_of_lt_one hq.le lq
  have b : HasSum (fun m : ℤ => q^m.natAbs) ((1-q)⁻¹+(1-q)⁻¹*q) := by
    have h := a.int_rec (a.mul_right q)
    apply h.congr_fun
    intro m
    cases m with
    | ofNat n => rfl
    | negSucc n => exact (pow_succ q n).symm
  have e := b.summable.sum_le_tsum (Finset.univ.image z) (fun i _ => pow_nonneg hq.le _)
  rw [Finset.sum_image hz.injOn,b.tsum_eq] at e
  have u : (1-q)⁻¹*q≤(1-q)⁻¹ := mul_le_of_le_one_right
    (inv_nonneg.mpr (sub_nonneg.mpr lq.le)) lq.le
  have p : (1-q)⁻¹≤1+1/t := geometric_cost ht
  simp_rw [mul_comm (-t),Real.exp_nat_mul]
  change (∑ j,q^(z j).natAbs)≤_
  linarith only [e,u,p]

/-- R21 §2: each free three-dimensional site costs only a fixed power
of the reciprocal decay rate, independently of both slab dimensions. -/
theorem slab_exponential_sum (i : I) {t : ℝ} (ht : 0<t) :
    (∑ j,Real.exp (-t*slabDistance i j))≤(2*(1+1/t))^3 := by
  let x := fun j : Fin (n+1) => (j.val:ℤ)-i.1.val
  let y := fun j : ZMod M => (j-i.2.1).valMinAbs
  let z := fun j : ZMod M => (j-i.2.2).valMinAbs
  have a := displacement_sum x (fun j k h => Fin.ext (by unfold x at h; omega)) ht
  have b := displacement_sum y (fun _ _ h =>
    sub_left_inj.mp (ZMod.injective_valMinAbs h)) ht
  have c := displacement_sum z (fun _ _ h =>
    sub_left_inj.mp (ZMod.injective_valMinAbs h)) ht
  let f := fun m : ℤ => Real.exp (-t*m.natAbs)
  have e : (∑ j,Real.exp (-t*slabDistance i j))=
      (∑ j,f (x j))*(∑ j,f (y j))*(∑ j,f (z j)) := by
    simp only [Fintype.sum_prod_type,slabDistance,slabSteps,Nat.cast_add,mul_add,Real.exp_add,
      x,y,z,f]
    simp only [←Finset.mul_sum,←Finset.sum_mul]
  rw [e,pow_succ,sq]
  exact mul_le_mul (mul_le_mul a b (by positivity) (by positivity)) c (by positivity) (by positivity)


end
end SlabHeat3D
