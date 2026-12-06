import SlabHeat3D.MixedRootBasis
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℝ
variable {U V : Matrix ι ι ℝ} {ν : ℝ}

private theorem frequency_floor (u : U.PosDef)
    (gap : ∀ x,ν^2*(∑ i,(x i)^2)≤x ⬝ᵥ ((U*U) *ᵥ x)) (i : ι) :
    ν≤u.isHermitian.eigenvalues i := by
  let x := (u.isHermitian.eigenvectorBasis i).ofLp
  have nz : x≠0 := by
    intro e
    apply u.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
    exact congrArg (WithLp.toLp 2) e
  obtain ⟨j,hj⟩ : ∃ j,x j≠0 := by
    by_contra! h
    exact nz (funext h)
  have p : 0<∑ j,(x j)^2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩
  have e : U *ᵥ x=u.isHermitian.eigenvalues i • x :=
    u.isHermitian.mulVec_eigenvectorBasis i
  have b := gap x
  rw [←mulVec_mulVec,e,mulVec_smul,e,smul_smul,dotProduct_smul,smul_eq_mul,←sq] at b
  simp only [dotProduct,←sq] at b
  exact le_of_sq_le_sq (le_of_mul_le_mul_right b p) (u.eigenvalues_pos i).le

/-- R6 after (51). Apply the divided difference in the two spectral
bases. The pinned lower bound on the first frequency suffices. -/
theorem root_difference_mass (u : U.PosDef) (v : V.PosDef) (hn : 0<ν)
    (gap : ∀ x,ν^2*(∑ i,(x i)^2)≤x ⬝ᵥ ((U*U) *ᵥ x)) :
    ν^2*rootMass (U-V)≤rootMass (U*U-V*V) := by
  let P := u.isHermitian.eigenvectorUnitary
  let Q := v.isHermitian.eigenvectorUnitary
  rw [←root_mass_mixed P Q,←root_mass_mixed P Q (U*U-V*V),rootMass,rootMass,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  have e := root_mixed_entry u.isHermitian v.isHermitian i j
  dsimp only at e
  rw [e,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn.le
    ((frequency_floor u gap i).trans (le_add_of_nonneg_right (v.eigenvalues_pos j).le)) 2)
    (sq_nonneg _)

end
end SlabHeat3D
