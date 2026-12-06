import SlabHeat3D.CollisionMixedBlock
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem mixed_rank_le (A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) :
    (A.submatrix (fun i => (0,i)) (fun j => (1,j))).rank≤A.rank := by
  let B := A.submatrix (fun i => (0,i)) (Equiv.refl _)
  have r : B.rank≤A.rank := Matrix.rank_submatrix_le _ _ _
  have c := Matrix.rank_submatrix_le (fun j : Fin 3 => ((1:Fin 3),j)) (Equiv.refl _) B.transpose
  rw [Matrix.rank_transpose B] at c
  rw [←Matrix.rank_transpose]
  exact c.trans r

/-- R6 before (54), at every point with a nondegenerate dependent leg,
including critical points of the full phase. -/
theorem collision_rank_three {ν : ℝ} (p : 0<ν) (k : FreeWaves)
    (h : (dispersionHessian ν (collisionWaves k 3)).det≠0) :
    3≤(collisionHessian ν k).rank := by
  have r := mixed_rank_le (collisionHessian ν k)
  rw [collision_mixed_block p] at r
  have u : IsUnit (-dispersionHessian ν (collisionWaves k 3)) := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h
  simpa only [Matrix.rank_of_isUnit _ u,Fintype.card_fin] using r

theorem weak_collision_rank {ν : ℝ} (p : 0<ν) {L : Filter ℝ} [L.NeBot]
    (l : L≤𝓝[>] 0) {ρ : FiniteMeasure FreeWaves}
    (t : Tendsto (finiteResonance ν p) L (𝓝 ρ)) :
    ∀ᵐ k ∂(ρ : Measure FreeWaves),(collisionHessian ν k).IsSymm ∧
      3≤(collisionHessian ν k).rank := by
  filter_upwards [weak_regular_legs p l t] with k h
  exact ⟨collision_hessian_symm p k,collision_rank_three p k (h 3)⟩

end
end SlabHeat3D
