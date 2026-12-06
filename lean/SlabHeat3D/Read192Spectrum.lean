import SlabHeat3D.ForwardEnergyRoot
namespace SlabHeat3D.EulerSum
open Finset Set Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "K" => physicalHartree n M p zero_le_one a s

/-- Pinning gives a single compact interval away from zero for every open slab. -/
theorem spectrum192 : spectrum ℝ K ⊆ Icc (ν^2) (forwardCost ν 1 ^ 2) := by
  have h := (physical_Hartree_posDef (n:=n) (M:=M) p zero_le_one a s).isHermitian
  have herm (r : ℝ) : IsHermitian (algebraMap ℝ Mat r) := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp [IsHermitian]
  have diag (x : S → ℝ) (r : ℝ) :
      x ⬝ᵥ ((algebraMap ℝ Mat r) *ᵥ x)=r*∑ i,x i^2 := by
    rw [Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec,dotProduct_smul]
    simp [dotProduct,sq]
  have lo : algebraMap ℝ Mat (ν^2)≤K := by
    refine Matrix.le_iff.mpr (.of_dotProduct_mulVec_nonneg (h.sub (herm _)) ?_)
    intro x
    rw [star_trivial,sub_mulVec,dotProduct_sub,diag,sub_nonneg]
    exact physical_hartree_coercive zero_le_one a
      (fun i => ((physical_hartree_self_consistent (n:=n) (M:=M) p zero_le_one a s).1 i).1.le) x
  have hi : K≤algebraMap ℝ Mat (forwardCost ν 1 ^ 2) := by
    refine Matrix.le_iff.mpr (.of_dotProduct_mulVec_nonneg ((herm _).sub h) ?_)
    intro x
    rw [star_trivial,sub_mulVec,dotProduct_sub,diag,sub_nonneg,←physical_energy_root_square,
      ←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,forward_root_symmetric]
    simpa only [dotProduct,←sq] using forward_root_bound p zero_le_one a s x
  exact fun x hx => ⟨(algebraMap_le_iff_le_spectrum h.isSelfAdjoint).mp lo x hx,
    (le_algebraMap_iff_spectrum_le h.isSelfAdjoint).mp hi x hx⟩

end
end SlabHeat3D.EulerSum
