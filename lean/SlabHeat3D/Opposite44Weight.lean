import SlabHeat3D.Opposite44Matrix
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ

/-- R11 (96). The right factor is transposed in the physical bilinear
pair. Only the real propagator may be written with an adjoint. -/
theorem opposite44_weight (U : Root) (t : ℝ) (L R F : Mat) (w : J → ℂ)
    (hw : ∀ i,‖w i‖≤1) :
    ‖Matrix.trace ((evolutionMatrix U t)ᴴ*Rᵀ*Matrix.diagonal w*L*evolutionMatrix U t*F) /
      (slabVolume n M:ℂ)‖≤
      absDiag44 (L*evolutionMatrix U t*F*(R*evolutionMatrix U t)ᵀ) := by
  let E := evolutionMatrix U t
  have r : Eᴴ=Eᵀ := by
    ext i j
    simp [E,evolutionMatrix]
  let A := L*E*F*(R*E)ᵀ
  have c : Matrix.trace (Eᴴ*Rᵀ*Matrix.diagonal w*L*E*F)=Matrix.trace (Matrix.diagonal w*A) := by
    rw [r,←Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [A,Matrix.mul_assoc]
  rw [c,norm_div,Complex.norm_real,Real.norm_of_nonneg slab_volume_pos.le]
  apply div_le_div_of_nonneg_right _ slab_volume_pos.le
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw i)

end
end SlabHeat3D.EulerSum
