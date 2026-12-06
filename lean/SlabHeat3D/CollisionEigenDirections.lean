import SlabHeat3D.WeakCollisionRank
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


open Matrix
open scoped Matrix
local notation "I" => Fin 3 × Fin 3

/-- R6 uses the full symmetric Hessian. The invertible mixed block need
not be a nondegenerate restriction to either coordinate triple. -/
theorem collision_eigen_directions {ν : ℝ} (p : 0<ν) (k : FreeWaves)
    (r : (dispersionHessian ν (collisionWaves k 3)).det≠0) :
    ∃ (v : Fin 3 → WaveOffsets) (d : Fin 3 → ℝ),(∀ i,d i≠0) ∧
      ∀ i j,fderiv ℝ (fderiv ℝ (collisionChart ν k)) 0 (v i) (v j)=
        if i=j then d i else 0 := by
  let H := collisionHessian ν k
  have h : H.IsHermitian := by
    change Hᴴ=H
    rw [conjTranspose_eq_transpose_of_trivial]
    exact collision_hessian_symm p k
  let P : Matrix I I ℝ := h.eigenvectorUnitary
  have unit : Pᵀ*P=1 := by
    rw [←conjTranspose_eq_transpose_of_trivial,←star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  have e : Pᵀ*H*P=diagonal h.eigenvalues := by
    have a := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at a
    calc
      _ = Pᵀ*(P*diagonal h.eigenvalues*Pᵀ)*P := congrArg (fun A => Pᵀ*A*P) a
      _ = _ := by rw [mul_assoc Pᵀ _ P,mul_assoc _ Pᵀ P,unit,mul_one,←mul_assoc,unit,one_mul]
  let J := {i // h.eigenvalues i≠0}
  have n : 3≤Fintype.card J := h.rank_eq_card_non_zero_eigs ▸ collision_rank_three p k r
  let a := fun i : Fin 3 => (Fintype.equivFin J).symm (Fin.castLE n i)
  have inj : Function.Injective (fun i => (a i).val) := by
    intro i j t
    exact Fin.ext (congrArg (@Fin.val (Fintype.card J)) ((Fintype.equivFin J).symm.injective (Subtype.ext t)))
  let v := fun i => ∑ s : I,P s (a i).val • collisionDirection s
  refine ⟨v,fun i => h.eigenvalues (a i).val,fun i => (a i).property,fun i j => ?_⟩
  have b := congrFun (congrFun e (a i).val) (a j).val
  simp only [diagonal_apply,show (a i).val=(a j).val ↔ i=j from inj.eq_iff] at b
  refine Eq.trans ?_ b
  simp only [v,map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,Matrix.mul_apply,transpose_apply,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  change _=P t (a i).val*fderiv ℝ (fderiv ℝ (collisionChart ν k)) 0
    (collisionDirection t) (collisionDirection s)*P s (a j).val
  ring

end
end SlabHeat3D
