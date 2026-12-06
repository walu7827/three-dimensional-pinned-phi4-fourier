import SlabHeat3D.VariationOperators
import SlabHeat3D.SlabStiffnessRows
import SlabHeat3D.HartreeEnergyRoot
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
local notation "J" => SlabCoord (Site n M)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "μ" => staticLaw ν g ε v h
local notation "I" => Site n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H" => physicalHartree n M hν hg he hs
variable {k l L : ℕ}

open Matrix

def forwardCost (ν g : ℝ) := 1+4*ν^2+12*g

include hg in
theorem forward_cost_one : 1≤forwardCost ν g := by
  unfold forwardCost
  nlinarith [sq_nonneg ν]

theorem forward_stiffness_row (i : I) : (∑ j,|H i j|)≤forwardCost ν g := by
  have hdiag : 0<H i i := (physical_Hartree_posDef hν hg he hs).diag_pos
  have upper : H i i≤ν^2+3*ε*v i+6*g := stiffness_diagonal_le hg i
  have c : 3*ε*v i≤ν^2 := by
    have a := ((physical_hartree_self_consistent hν hg he hs).1 i).2
    calc
      _≤3*ε*(1/ν^2) := mul_le_mul_of_nonneg_left a (by positivity)
      _≤ν^2 := by
        rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0<ν^2)]
        nlinarith only [hs]
  have e (j : I) : |H i j|=(if i=j then 2*H i i else 0)-H i j := by
    split
    · rename_i h; subst j; rw [abs_of_pos hdiag]; ring
    · rename_i h
      rw [zero_sub,abs_of_nonpos (show H i j≤0 from stiffness_off_diagonal hg i j h)]
  simp_rw [e]
  rw [Finset.sum_sub_distrib]
  have mass : (∑ j,H i j)=ν^2+3*ε*v i := stiffness_row_mass _ _ _ _ _
  rw [mass,Finset.sum_ite_eq,if_pos (mem_univ i)]
  unfold forwardCost
  linarith only [upper,c,sq_nonneg ν]

theorem forward_root_symmetric : Uᵀ=U := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (physical_energy_root_posDef (n:=n) (M:=M) hν hg he hs).isHermitian.eq

/-- Uniform Euclidean bound on the forward Hartree square root.
Use the stiffness matrix before estimating the quadratic form. -/
theorem forward_root_bound (x : Field n M) :
    (∑ i,((U *ᵥ x) i)^2)≤forwardCost ν g^2*∑ i,x i^2 := by
  have h1 := forward_cost_one (ν:=ν) hg
  have ht : Hᵀ=H := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (physical_Hartree_posDef (n:=n) (M:=M) hν hg he hs).isHermitian.eq
  have col (j : I) : (∑ i,|H i j|)≤forwardCost ν g := by
    have e (i : I) : H i j=H j i := congrArg (fun B : Matrix I I ℝ => B j i) ht
    simp_rw [e]
    exact forward_stiffness_row hν hg he hs j
  have a : (∑ i,((H *ᵥ x) i)^2)≤forwardCost ν g^2*∑ i,x i^2 :=
    absolute_rows_operator H (zero_le_one.trans h1) (forward_stiffness_row hν hg he hs) col x
  have b : (∑ i,x i^2)≤forwardCost ν g^2*∑ i,x i^2 :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)
  have e : (U *ᵥ x) ⬝ᵥ (U *ᵥ x)=x ⬝ᵥ (H *ᵥ x) := by
    rw [dotProduct_mulVec,←mulVec_transpose,forward_root_symmetric,mulVec_mulVec,
      physical_energy_root_square,dotProduct_comm]
  simp only [dotProduct,←sq] at e
  have d : 2*(∑ i,x i*(H *ᵥ x) i)≤(∑ i,x i^2)+∑ i,((H *ᵥ x) i)^2 := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => by nlinarith only [sq_nonneg (x i-(H *ᵥ x) i)])
  linarith only [a,b,e,d]

end
end SlabHeat3D
