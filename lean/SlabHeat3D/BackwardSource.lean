import SlabHeat3D.SourceFrameError
import SlabHeat3D.FrameReflections
import SlabHeat3D.ImpactReversal
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

/-- R13 after (113), in dX dk. There is no complex conjugation in
the pairing with the backward impact transform. -/
def backwardSource (ν ℓ η : ℝ) (f : PacketPoint → ℂ) :=
  ∫ q,f (framePoint q)*faceImpactSymbol ν ℓ η ℓ (framePoint q) false ∂frameLaw

theorem backward_source_integrable {ν : ℝ} (hν : 0<ν) (ℓ η : ℝ)
    {f : PacketPoint → ℂ} (c : Continuous f) :
    Integrable (fun q => f (framePoint q)*faceImpactSymbol ν ℓ η ℓ (framePoint q) false) frameLaw := by
  obtain ⟨G,b⟩ := packet_symbol_bounded c
  have p : Continuous framePoint := by unfold framePoint; fun_prop
  apply Integrable.of_bound (((c.comp p).measurable.mul
    (source_symbol_measurable hν ℓ η false)).aestronglyMeasurable) (|G| *(1/2))
  filter_upwards [frame_interior] with q h
  rw [norm_mul]
  exact mul_le_mul ((b _ (Ioo_subset_Icc_self h.1)).trans (le_abs_self _))
    (face_impact_bound hν _ _ _ _ _) (norm_nonneg _) (abs_nonneg _)

/-- Both branch contributions agree after reversing all wave numbers.
Their sum cancels the quadratic Wick factor 1/2. -/
theorem backward_source_branches {ν : ℝ} (hν : 0<ν) (ℓ η : ℝ)
    {f : PacketPoint → ℂ} (c : Continuous f) :
    (1/2:ℂ)*(∫ q,∑ s,f (branchPoint s q.1 q.2)*
      faceImpactSymbol ν ℓ η ℓ (framePoint q) (!s) ∂frameLaw)=backwardSource ν ℓ η f := by
  let a := fun q => f (framePoint q)*faceImpactSymbol ν ℓ η ℓ (framePoint q) false
  have i : Integrable a frameLaw := backward_source_integrable hν ℓ η c
  have r := frame_reverse_preserving
  have j := (r.integrable_comp i.aestronglyMeasurable).mpr i
  have e : (∫ q,a (frameReverse q) ∂frameLaw)=∫ q,a q ∂frameLaw := by
    have v : AEStronglyMeasurable a (Measure.map frameReverse frameLaw) := by
      rw [r.map_eq]; exact i.aestronglyMeasurable
    exact (integral_map r.measurable.aemeasurable v).symm.trans (by rw [r.map_eq])
  have b (q : FrameSpace) : (∑ s,f (branchPoint s q.1 q.2)*
      faceImpactSymbol ν ℓ η ℓ (framePoint q) (!s))=a q+(a ∘ frameReverse) q := by
    have h : framePoint (frameReverse q)=reverseWave (framePoint q) := by
      simp [framePoint,frameReverse,reverseWave,unit_angle_reverse]
    rw [Fintype.sum_bool,Function.comp_apply]
    unfold a
    rw [h,reverse_impact]
    rfl
  simp_rw [b]
  rw [integral_add i j]
  change (1/2:ℂ)*((∫ q,a q ∂frameLaw)+(∫ q,a (frameReverse q) ∂frameLaw))=∫ q,a q ∂frameLaw
  rw [e]
  ring

end
end SlabHeat3D
