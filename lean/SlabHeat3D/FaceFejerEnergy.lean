import SlabHeat3D.FaceFejer
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

/-- R6 (51), matrix L² approximation of the actual symbol (45) with
the position extended periodically. The bound is independent of order. -/
theorem face_fejer_energy_limit {ν : ℝ} (hν : 0<ν) (ℓ l q : ℝ) :
    Tendsto (fun n => matrixSymbolEnergy
      (faceSymbolDifference (faceImpactSymbol ν ℓ l q) (faceFejer ν ℓ l q n))) atTop (𝓝 0) := by
  let f := faceMatrixEntry ν ℓ l q
  let P := faceFejer ν ℓ l q
  let D := fun n i j t => ‖f i j (framePoint t)-slabSymbol (P n) (framePoint t) i j‖^2
  let A := fun n t => ∑ i,∑ j,D n i j t
  have c : Continuous framePoint := by unfold framePoint; fun_prop
  have m (n i j) : AEStronglyMeasurable (D n i j) frameLaw :=
    ((face_entry_measurable hν ℓ l q i j).sub
      (((slab_symbol_continuous (P n) i j).comp c).aestronglyMeasurable)).norm.pow 2
  have ma (n) : AEStronglyMeasurable (A n) frameLaw := by
    simp only [A,Fintype.sum_bool]
    exact ((m n true true).add (m n true false)).add ((m n false true).add (m n false false))
  have b (n) : ∀ᵐ t ∂frameLaw,‖A n t‖≤16 := by
    filter_upwards with t
    have u (i j : Bool) : D n i j t≤4 := by
      have a : ‖f i j (framePoint t)-slabSymbol (P n) (framePoint t) i j‖≤1+1 :=
        (norm_sub_le _ _).trans (add_le_add (face_matrix_bound hν ℓ l q i j _)
          (face_fejer_bound hν ℓ l q n _ i j))
      exact (pow_le_pow_left₀ (norm_nonneg _) a 2).trans_eq (by norm_num)
    have p : 0≤A n t := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg p]
    simp only [A,Fintype.sum_bool]
    linarith only [u true true,u true false,u false true,u false false]
  have v : ∀ᵐ t ∂frameLaw,Tendsto (fun n => A n t) atTop (𝓝 0) := by
    filter_upwards [face_fejer_ae hν ℓ l q] with t ht
    have e (i j : Bool) : Tendsto (fun n => D n i j t) atTop (𝓝 0) := by
      have u := ((ht i j).const_sub (faceMatrixEntry ν ℓ l q i j (framePoint t))).norm.pow 2
      rw [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at u
      exact u
    simpa only [A,Fintype.sum_bool,add_zero] using
      ((e true true).add (e true false)).add ((e false true).add (e false false))
  have h := tendsto_integral_of_dominated_convergence (fun _ => (16:ℝ)) ma
    (integrable_const _) b (f:=fun _ => 0) v
  rw [integral_zero] at h
  exact h

end
end SlabHeat3D
