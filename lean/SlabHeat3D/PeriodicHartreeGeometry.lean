import SlabHeat3D.HartreeLayers
import Mathlib.Logic.Equiv.Fin.Rotate
namespace SlabHeat3D
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

def closingIncidence : Matrix (Face M) I ℝ := fun a => Pi.single (left a) 1-Pi.single (right a) 1

def torusHartree (ν g ε : ℝ) (v : Field n M) :=
  hartreeMatrix ν g ε v+g • (closingIncidenceᵀ*closingIncidence)

theorem closing_incidence_action (q : Field n M) (a : Face M) :
    (closingIncidence *ᵥ q) a=q (left a)-q (right a) := by
  change (Pi.single (left a) (1:ℝ)-Pi.single (right a) 1) ⬝ᵥ q=_
  rw [sub_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul]

theorem torus_bilinear (ν g ε : ℝ) (v x y : Field n M) :
    x ⬝ᵥ (torusHartree ν g ε v *ᵥ y)=x ⬝ᵥ (hartreeMatrix ν g ε v *ᵥ y)+
      g*∑ a : Face M,(x (left a)-x (right a))*(y (left a)-y (right a)) := by
  rw [torusHartree,add_mulVec,dotProduct_add,smul_mulVec,dotProduct_smul,←mulVec_mulVec,
    dotProduct_mulVec x closingIncidenceᵀ,vecMul_transpose]
  simp only [smul_eq_mul,dotProduct,closing_incidence_action]

theorem torus_hartree_posDef {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) {v : Field n M} (hv : ∀ i,0≤v i) :
    (torusHartree ν g ε v).PosDef := by
  apply (physical_hartree_posDef hν hg hε hv).add_posSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_conjTranspose_mul_self (closingIncidence (n:=n) (M:=M))).smul hg

def cycleDifference (h : I) (q : Field n M) (i : I) := (q i-q (i+h))+(q i-q (i-h))
def normalUnit (n M : ℕ) : Site n M := (1,0)
def yUnit (n M : ℕ) : Site n M := (0,1,0)
def zUnit (n M : ℕ) : Site n M := (0,0,1)
private def cycleForm (h : I) (x y : Field n M) := ∑ i,(x (i+h)-x i)*(y (i+h)-y i)

private theorem periodicize_normal (x y : Field n M) :
    cycleForm (normalUnit n M) x y=
      (∑ r : Fin n,∑ a : Face M,(x (r.succ,a)-x (r.castSucc,a))*(y (r.succ,a)-y (r.castSucc,a)))+
      ∑ a : Face M,(x (left a)-x (right a))*(y (left a)-y (right a)) := by
  unfold cycleForm; rw [Fintype.sum_prod_type,Fin.sum_univ_castSucc]
  have s (r : Fin n) : r.castSucc+1=r.succ := (finRotate_succ_apply _).symm.trans (finRotate_of_lt r.isLt)
  have t : Fin.last n+1=0 := (finRotate_succ_apply _).symm.trans finRotate_last
  simp only [normalUnit,Prod.mk_add_mk,add_zero,s,t,left,right]

private theorem cycle_by_parts (h : I) (x y : Field n M) :
    cycleForm h x y=∑ i,x i*cycleDifference h y i := by
  let e : I ≃ I := {toFun := fun i => i+h,invFun := fun i => i-h,left_inv := fun _ => by simp,right_inv := fun _ => by simp}
  have move := e.sum_comp (fun j => x j*(y j-y (j-h)))
  change (∑ i,x (i+h)*(y (i+h)-y ((i+h)-h)))=_ at move
  simp only [add_sub_cancel_right] at move
  unfold cycleForm cycleDifference
  simp only [sub_mul,Finset.sum_sub_distrib,move,mul_add,Finset.sum_add_distrib]
  simp only [mul_sub,Finset.sum_sub_distrib]; ring

/-- All six periodic neighbors with their physical multiplicities.
The new spring closes the normal direction, including lengths one and two. -/
theorem torus_hartree_stencil (ν g ε : ℝ) (v q : Field n M) (i : I) :
    (torusHartree ν g ε v *ᵥ q) i=(ν^2+3*ε*v i)*q i+
      g*(cycleDifference (normalUnit n M) q i+cycleDifference (yUnit n M) q i+cycleDifference (zUnit n M) q i) := by
  let x : Field n M := Pi.single i 1
  have h := torus_bilinear ν g ε v x q
  rw [hartree_bilinear] at h
  have ey (s : I) : s+yUnit n M=(s.1,shiftY s.2) := by rcases s with ⟨r,a,b⟩; simp [yUnit,shiftY]
  have ez (s : I) : s+zUnit n M=(s.1,shiftZ s.2) := by rcases s with ⟨r,a,b⟩; simp [zUnit,shiftZ]
  have bonds : (slabIncidence *ᵥ x) ⬝ᵥ (slabIncidence *ᵥ q)=
      (∑ r : Fin n,∑ a : Face M,(x (r.succ,a)-x (r.castSucc,a))*(q (r.succ,a)-q (r.castSucc,a)))+
      (cycleForm (yUnit n M) x q+cycleForm (zUnit n M) x q) := by
    simp only [dotProduct,slab_incidence_apply,Fintype.sum_sum_type,slabBondEnds,cycleForm,ey,ez,Fintype.sum_prod_type]
  rw [bonds] at h
  have form := periodicize_normal x q
  have rhs (s : I) : (ν^2+3*ε*v s)*x s*q s=x s*((ν^2+3*ε*v s)*q s) := by ring
  simp_rw [rhs] at h
  change x ⬝ᵥ (torusHartree ν g ε v *ᵥ q)=x ⬝ᵥ _+_+_ at h
  simp only [x,single_dotProduct,one_mul] at h
  rw [cycle_by_parts] at form
  rw [cycle_by_parts,cycle_by_parts] at h
  simp only [x,Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at h form
  linarith only [h,congrArg (g* ·) form]

end
end SlabHeat3D
