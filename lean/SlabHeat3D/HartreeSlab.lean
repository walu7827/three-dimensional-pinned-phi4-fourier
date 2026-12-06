import SlabHeat3D.Slab
import Mathlib.Analysis.Matrix.Order

namespace SlabHeat3D
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {n M : ℕ} [NeZero M]

/-- Normal bonds occur once between neighboring layers. The other two
summands retain the periodic multiplicities of the actual Hamiltonian. -/
abbrev SlabBond (n M : ℕ) := (Fin n × Face M) ⊕ (Site n M ⊕ Site n M)

def slabBondEnds : SlabBond n M → Site n M × Site n M
  | .inl (j,a) => ((j.castSucc,a),(j.succ,a))
  | .inr (.inl i) => (i,(i.1,shiftY i.2))
  | .inr (.inr i) => (i,(i.1,shiftZ i.2))

def slabIncidence : Matrix (SlabBond n M) (Site n M) ℝ := fun e =>
  Pi.single (slabBondEnds e).2 1 - Pi.single (slabBondEnds e).1 1

def hartreeMatrix (ν g ε : ℝ) (v : Field n M) : Matrix (Site n M) (Site n M) ℝ :=
  diagonal (fun i => ν^2+3*ε*v i)+g • (slabIncidenceᵀ*slabIncidence)

theorem slab_incidence_apply (e : SlabBond n M) (q : Field n M) :
    (slabIncidence *ᵥ q) e=q (slabBondEnds e).2-q (slabBondEnds e).1 := by
  change (Pi.single (slabBondEnds e).2 (1:ℝ)-Pi.single (slabBondEnds e).1 1) ⬝ᵥ q=_
  rw [sub_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul]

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
  simp only [dotProduct,slab_incidence_apply,slabBondEnds,Fintype.sum_sum_type,Fintype.sum_prod_type,potential,
    mul_zero,zero_mul,add_zero,zero_div,Finset.sum_add_distrib,←sq]
  try simp_rw [←Finset.sum_div]
  ring

theorem physical_hartree_posDef {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {v : Field n M} (hv : ∀ i,0≤v i) : (hartreeMatrix ν g ε v).PosDef := by
  apply PosDef.add_posSemidef
  · exact PosDef.diagonal (fun i => by have := hv i; positivity)
  · simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self (slabIncidence (n:=n) (M:=M))).smul hg

theorem physical_hartree_coercive {ν g ε : ℝ} (hg : 0≤g) (hε : 0≤ε)
    {v : Field n M} (hv : ∀ i,0≤v i) (x : Field n M) :
    ν^2*(∑ i,x i^2)≤x ⬝ᵥ (hartreeMatrix ν g ε v *ᵥ x) := by
  rw [hartree_bilinear,Finset.mul_sum]
  apply le_add_of_le_of_nonneg
  · apply Finset.sum_le_sum; intro i _; nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) hε) (hv i)) (sq_nonneg (x i))]
  · apply mul_nonneg hg; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)

end
end SlabHeat3D
