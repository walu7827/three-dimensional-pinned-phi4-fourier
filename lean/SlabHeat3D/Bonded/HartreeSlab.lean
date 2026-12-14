import SlabHeat3D.HartreeSlab
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Slab
namespace SlabHeat3D.Bonded
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]

/-- `√w` on a normal bond, `1` on a transverse one. -/
def bondScale : SlabBond n M → ℝ
  | .inl (j,_) => Real.sqrt (bondW j)
  | .inr _ => 1

/-- The weighted incidence matrix: `Iᵀ I` is the weighted graph Laplacian. -/
def slabIncidence : Matrix (SlabBond n M) (Site n M) ℝ := fun e =>
  bondScale e • (Pi.single (slabBondEnds e).2 1 - Pi.single (slabBondEnds e).1 1)

def hartreeMatrix (ν g ε : ℝ) (v : Field n M) : Matrix (Site n M) (Site n M) ℝ :=
  diagonal (fun i => ν^2+3*ε*v i)+g • (slabIncidenceᵀ*slabIncidence)

theorem slab_incidence_apply (e : SlabBond n M) (q : Field n M) :
    (slabIncidence *ᵥ q) e=bondScale e*(q (slabBondEnds e).2-q (slabBondEnds e).1) := by
  change (bondScale e • (Pi.single (slabBondEnds e).2 (1:ℝ)-Pi.single (slabBondEnds e).1 1)) ⬝ᵥ q=_
  rw [smul_dotProduct,sub_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul,smul_eq_mul]

theorem hartree_bilinear (ν g ε : ℝ) (v x y : Field n M) :
    x ⬝ᵥ (hartreeMatrix ν g ε v *ᵥ y)=
      (∑ i,(ν^2+3*ε*v i)*x i*y i)+
      g*((slabIncidence *ᵥ x) ⬝ᵥ (slabIncidence *ᵥ y)) := by
  rw [hartreeMatrix,add_mulVec,dotProduct_add,smul_mulVec,dotProduct_smul,←mulVec_mulVec,dotProduct_mulVec x slabIncidenceᵀ,vecMul_transpose]
  congr 1; unfold dotProduct; apply Finset.sum_congr rfl
  intro i _; rw [mulVec_diagonal]; ring

theorem physical_harmonic_stiffness_energy (ν g : ℝ) (q : Field n M) :
    q ⬝ᵥ (hartreeMatrix ν g 0 (0:Field n M) *ᵥ q)=2*potential ν g 0 q := by
  rw [hartree_bilinear]
  have sqw (j : Fin n) (t : ℝ) : Real.sqrt (bondW j)*t*(Real.sqrt (bondW j)*t)=bondW j*t^2 := by
    rw [show Real.sqrt (bondW j)*t*(Real.sqrt (bondW j)*t)=(Real.sqrt (bondW j))^2*t^2 by ring,
      Real.sq_sqrt (bondW_nonneg j)]
  simp only [dotProduct,slab_incidence_apply,slabBondEnds,bondScale,one_mul,sqw,Fintype.sum_sum_type,Fintype.sum_prod_type,potential,
    mul_zero,zero_mul,add_zero,zero_div,Finset.sum_add_distrib,←sq]
  try simp_rw [←Finset.sum_div]
  ring_nf; simp only [Real.sq_sqrt (bondW_nonneg _)]; ring

theorem physical_hartree_posDef {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {v : Field n M} (hv : ∀ i,0≤v i) : (hartreeMatrix ν g ε v).PosDef := by
  apply PosDef.add_posSemidef
  · exact PosDef.diagonal (fun i => by have := hv i; positivity)
  · simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self (slabIncidence (n:=n) (M:=M))).smul hg

end
end SlabHeat3D.Bonded
