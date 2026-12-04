import SlabHeat3D.HartreeFixedPoint

namespace SlabHeat3D
open Matrix
open scoped BigOperators Matrix MatrixOrder
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}

def hartreeEnergyRoot (n M : ℕ) [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4) :=
  CFC.sqrt (physicalHartree n M hν hg hε hs)

variable (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs
local notation "A" => physicalHartree n M hν hg hε hs

private theorem root_posDef {B : Matrix (Site n M) (Site n M) ℝ} (hB : B.PosDef) : (CFC.sqrt B).PosDef :=
  hB.isStrictlyPositive.sqrt.posDef

theorem physical_energy_root_posDef : (U).PosDef :=
  root_posDef (physical_Hartree_posDef hν hg hε hs)

theorem physical_energy_root_square : U*U=A := by
  rw [←sq]; exact CFC.sq_sqrt _ (physical_Hartree_posDef hν hg hε hs).posSemidef.nonneg

theorem physical_energy_root_inverse : U⁻¹*U=1 ∧ U*U⁻¹=1 ∧ U⁻¹ᵀ=U⁻¹ := by
  have h := physical_energy_root_posDef (n:=n) (M:=M) hν hg hε hs
  have hd := (U).isUnit_iff_isUnit_det.mp h.isUnit
  exact ⟨nonsing_inv_mul _ hd,mul_nonsing_inv _ hd,by simpa only [conjTranspose_eq_transpose_of_trivial] using h.inv.isHermitian.eq⟩

/-- Euclidean quadratic bound for the inverse square root used on each
position leg. No supremum-to-Euclidean dimension conversion occurs. -/
theorem physical_energy_inverse_root_bound (x : Field n M) :
    (∑ i,((U⁻¹ *ᵥ x) i)^2)≤(1/ν^2)*(∑ i,x i^2) := by
  let y := U⁻¹ *ᵥ x
  have hu := physical_energy_root_posDef (n:=n) (M:=M) hν hg hε hs
  have he : Uᵀ=U := by simpa only [conjTranspose_eq_transpose_of_trivial] using hu.isHermitian.eq
  have hx : U *ᵥ y=x := by
    dsimp only [y]; rw [mulVec_mulVec,(physical_energy_root_inverse (n:=n) (M:=M) hν hg hε hs).2.1,one_mulVec]
  have hc := physical_hartree_coercive (ν:=ν) hg hε
    (fun i => ((physical_hartree_self_consistent (n:=n) (M:=M) hν hg hε hs).1 i).1.le) y
  change ν^2*(∑ i,y i^2)≤y ⬝ᵥ (A *ᵥ y) at hc
  rw [←physical_energy_root_square hν hg hε hs,←mulVec_mulVec,hx,←he,dotProduct_mulVec,
    vecMul_transpose,hx] at hc
  change (∑ i,y i^2)≤_
  simp only [dotProduct,←sq] at hc
  rw [one_div,←div_eq_inv_mul]
  exact (le_div_iff₀ (sq_pos_of_pos hν)).mpr (by linarith only [hc])

end
end SlabHeat3D
