import SlabHeat3D.SlabStiffnessRows
import SlabHeat3D.WeightedNeumann

namespace SlabHeat3D
open Finset Matrix Filter
open scoped Matrix Real Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
variable {v : Field n M} (hv : ∀ i,0≤v i)
local notation "H" => hartreeMatrix ν g ε v

/-- Use six slots at every site. A missing outward bond gives a stay
in the nonnegative step matrix, and does not connect the faces. -/
def greenDenom (ν g ε : ℝ) (v : Conf) (i : I) := ν^2+3*ε*v i+6*g

def greenDiagonal (ν g ε : ℝ) (v : Conf) : Matrix I I ℝ :=
  Matrix.diagonal fun i => 1/greenDenom ν g ε v i

def greenStep (ν g ε : ℝ) (v : Conf) : Matrix I I ℝ :=
  1-greenDiagonal ν g ε v*hartreeMatrix ν g ε v

local notation "L" => greenDenom ν g ε v
local notation "D" => greenDiagonal ν g ε v
local notation "T" => greenStep ν g ε v

theorem green_step_entry (i j : I) :
    T i j=(if i=j then 1 else 0)-(1/L i)*H i j := by
  rw [greenStep,Matrix.sub_apply,Matrix.one_apply,greenDiagonal,Matrix.diagonal_mul]

theorem green_step_local (i j : I) (h : 1<slabSteps i j) : T i j=0 := by
  have ne : i≠j := by rintro rfl; simp [slab_steps_self] at h
  rw [green_step_entry,if_neg ne,stiffness_bond_support i j h,mul_zero,sub_zero]

include hν hg he hv
omit [NeZero M] hν hg in
theorem green_denom_lower (i : I) : ν^2+6*g≤L i := by
  unfold greenDenom
  have a := mul_nonneg (mul_nonneg (show (0:ℝ)≤3 by norm_num) he) (hv i)
  linarith only [a]

omit [NeZero M] in
theorem green_denom_pos (i : I) : 0<L i :=
  lt_of_lt_of_le (by positivity) (green_denom_lower he hv i)

omit [NeZero M] in
theorem green_diagonal_nonneg (i j : I) : 0≤D i j := by
  have a := green_denom_pos hν hg he hv i
  rw [greenDiagonal,Matrix.diagonal_apply]
  split <;> positivity

theorem green_step_nonneg (i j : I) : 0≤T i j := by
  have a := green_denom_pos hν hg he hv i
  rw [green_step_entry,sub_nonneg]
  split
  next e =>
    subst j
    rw [one_div,inv_mul_le_iff₀ a,mul_one]
    exact stiffness_diagonal_le hg i
  next ne =>
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (stiffness_off_diagonal hg i j ne)

theorem green_step_mass (i : I) :
    (∑ j,T i j)=6*g/L i := by
  simp only [green_step_entry,Finset.sum_sub_distrib,←Finset.mul_sum,stiffness_row_mass,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have a := green_denom_pos hν hg he hv i
  field_simp
  unfold greenDenom
  ring

theorem green_inverse_step : H⁻¹=D+T*H⁻¹ := by
  have p := physical_hartree_posDef hν hg he hv
  rw [greenStep,sub_mul,one_mul,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((H).isUnit_iff_isUnit_det.mp p.isUnit),mul_one]
  abel

theorem green_step_weight (a : ℝ) (ha : 0≤a) (i : I) :
    weightedRow slabDistance a T i≤6*g/(ν^2+6*g)*Real.exp a := by
  have t (j : I) : T i j*Real.exp (a*slabDistance i j)≤T i j*Real.exp a := by
    rcases le_or_gt (slabSteps i j) 1 with h|h
    · have b : slabDistance i j≤1 := by unfold slabDistance; exact_mod_cast h
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_right ha b))
        (green_step_nonneg hν hg he hv i j)
    · simp [green_step_local i j h]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => t j)).trans
  rw [←Finset.sum_mul,green_step_mass hν hg he hv]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (green_denom_lower he hv i))
    (Real.exp_pos _).le

theorem green_diagonal_weight (a : ℝ) (i : I) :
    weightedRow slabDistance a D i≤1/(ν^2+6*g) := by
  simp only [weightedRow,greenDiagonal,Matrix.diagonal_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,slab_distance_self,mul_zero,Real.exp_zero,mul_one]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (green_denom_lower he hv i)


end
end SlabHeat3D
