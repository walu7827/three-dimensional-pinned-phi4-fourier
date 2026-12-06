import SlabHeat3D.FejerPolynomial
import SlabHeat3D.FaceSymbolRegularity
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

/-- The concrete matrix polynomial used in (51) and after it. The
position coefficient is a period-one character times a scalar. -/
def faceFejer (ν ℓ l q : ℝ) := fejerPolynomial (faceMatrixEntry ν ℓ l q)

variable {ν : ℝ} (hν : 0<ν) (ℓ l q : ℝ)
include hν

theorem face_entry_measurable (i j : Bool) :
    AEStronglyMeasurable (fun t => faceMatrixEntry ν ℓ l q i j (framePoint t)) frameLaw := by
  let f := fun t => faceMatrixEntry ν ℓ l q i j (framePoint t)
  have c : Continuous framePoint := by unfold framePoint; fun_prop
  have h : ∀ᵐ t ∂frameLaw,ContinuousAt f t :=
    (face_matrix_regular hν ℓ l q i j).mono fun _ p => p.comp c.continuousAt
  have a : ContinuousOn f {t | ContinuousAt f t} := fun _ ht => ht.continuousWithinAt
  have v := a.aestronglyMeasurable (μ:=frameLaw) (measurableSet_of_continuousAt f)
  rw [Measure.restrict_eq_self_of_ae_mem (s:={t | ContinuousAt f t}) h] at v
  exact v

theorem face_fejer_value (n : ℕ) (x : PacketPoint) (i j : Bool) :
    slabSymbol (faceFejer ν ℓ l q n) x i j=frameMean (faceMatrixEntry ν ℓ l q i j) n x :=
  fejer_polynomial_value _ _ _ _ _ (face_matrix_bound hν ℓ l q i j)
    (face_entry_measurable hν ℓ l q i j)

/-- Uniform entry bound, also at the position seam and at grazing.
The matrix dimension is always two. No sum of absolute coefficients
enters the bound when the polynomial order grows. -/
theorem face_fejer_bound (n : ℕ) (x : PacketPoint) (i j : Bool) :
    ‖slabSymbol (faceFejer ν ℓ l q n) x i j‖≤1 := by
  rw [face_fejer_value hν]
  exact frame_mean_bound (face_matrix_bound hν ℓ l q i j) _ _

theorem face_fejer_ae :
    ∀ᵐ t ∂frameLaw,∀ i j,Tendsto (fun n => slabSymbol (faceFejer ν ℓ l q n) (framePoint t) i j)
      atTop (𝓝 (faceMatrixEntry ν ℓ l q i j (framePoint t))) := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  filter_upwards [frame_interior,face_matrix_regular hν ℓ l q i j] with t ht c
  simp_rw [face_fejer_value hν]
  exact frame_mean_limit zero_le_one (face_matrix_bound hν ℓ l q i j)
    (face_entry_measurable hν ℓ l q i j) ht.1 c

end
end SlabHeat3D
