import SlabHeat3D.SlabGreenComparison
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.HartreeSlab
import SlabHeat3D.Bonded.Slab
namespace SlabHeat3D.Bonded
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]
local notation "I" => Site n M

omit [NeZero M] in
private theorem min_edge (q : Field n M) (i a b : I) (hm : ∀ j,q i≤q j) :
    ((Pi.single i (1:ℝ) : Field n M) b-(Pi.single i (1:ℝ) : Field n M) a)*(q b-q a)≤0 := by
  classical
  by_cases hb : b=i <;> by_cases ha : a=i <;> simp [Pi.single_apply,hb,ha] <;> linarith only [hm a,hm b]

theorem open_hartree_minimum (ν g ε : ℝ) (hg : 0≤g) (v q : Field n M) (i : I) (hm : ∀ j,q i≤q j) :
    (hartreeMatrix ν g ε v *ᵥ q) i≤(ν^2+3*ε*v i)*q i := by
  have h := hartree_bilinear ν g ε v (Pi.single i 1) q
  rw [single_dotProduct,one_mul] at h
  have site : (∑ j,(ν^2+3*ε*v j)*(Pi.single i (1:ℝ) : Field n M) j*q j)=(ν^2+3*ε*v i)*q i := by
    classical
    simp [Pi.single_apply,mul_ite,ite_mul]
  rw [h,site]
  apply add_le_of_nonpos_right; apply mul_nonpos_of_nonneg_of_nonpos hg
  unfold dotProduct; apply Finset.sum_nonpos; intro e _
  rw [slab_incidence_apply,slab_incidence_apply]
  rw [show ∀ s x y : ℝ,s*x*(s*y)=(s*s)*(x*y) from fun s x y => by ring]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (min_edge _ _ _ _ hm)

private theorem green_positive {K : Matrix I I ℝ} {d : Field n M} (hK : K.PosDef) (hd : ∀ i,0<d i)
    (hm : ∀ (q : Field n M) (i : I),(∀ j,q i≤q j) → (K *ᵥ q) i≤d i*q i) (i j : I) : 0≤K⁻¹ i j := by
  let u := K⁻¹.col j
  have h : K *ᵥ u=Pi.single j 1 := by
    dsimp [u]; rw [←mulVec_single_one,mulVec_mulVec,mul_nonsing_inv K (K.isUnit_iff_isUnit_det.mp hK.isUnit),one_mulVec]
  obtain ⟨b,_,hb⟩ := Finset.univ.exists_min_image u Finset.univ_nonempty
  have hh := hm u b (fun x => hb x (Finset.mem_univ _))
  rw [h] at hh
  have pos : 0≤(Pi.single j (1:ℝ) : Field n M) b := by by_cases h : b=j <;> simp [Pi.single_apply,h]
  have non : 0≤u b := nonneg_of_mul_nonneg_right (pos.trans hh) (hd b)
  exact non.trans (hb i (Finset.mem_univ _))

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε in
theorem physical_green_nonnegative {v : Field n M} (hv : ∀ i,0≤v i) (i j : I) :
    0≤(hartreeMatrix ν g ε v)⁻¹ i j :=
  green_positive (d:=fun i => ν^2+3*ε*v i) (physical_hartree_posDef hν hg hε hv) (fun i => by have := hv i; positivity)
    (open_hartree_minimum ν g ε hg v) i j

end
end SlabHeat3D.Bonded
