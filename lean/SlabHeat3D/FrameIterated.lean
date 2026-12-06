import SlabHeat3D.FrameGrid
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

theorem cell_integral_unit (f : ℝ → ℝ) : (∫ x,f x ∂cellLaw)=unitMean f := by
  rw [cellLaw,integral_Ico_eq_integral_Ioc,unitMean,intervalIntegral.integral_of_le zero_le_one]

/-- Identify the product integral with the nested means used in R12.
The inner Fubini identities are only needed almost everywhere. -/
theorem frame_iterated_integral {f : FrameSpace → ℝ} (hf : Integrable f frameLaw) :
    (∫ q,f q ∂frameLaw)=∫ k,unitMean (fun x => unitMean (fun y =>
      unitMean (fun z => f (k,x,y,z)))) ∂waveHaar := by
  unfold frameLaw at *
  rw [integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with k h
  rw [integral_prod _ h,←cell_integral_unit]
  apply integral_congr_ae
  filter_upwards [h.prod_right_ae] with x t
  rw [integral_prod _ t,←cell_integral_unit]
  simp_rw [cell_integral_unit]

end
end SlabHeat3D
