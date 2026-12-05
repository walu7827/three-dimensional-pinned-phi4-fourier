import SlabHeat3D.RayShortTime
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ

/-- Use the same frame law and square norm as (113). In particular the
integral representing each squared error is integrable. -/
theorem ray_entry_energy {a : ℕ → PacketPoint → ℂ} {f : PacketPoint → ℂ}
    (h : RayEntryLimit a f) :
    (∀ n,Integrable (fun q => ‖a n (framePoint q)-f (framePoint q)‖^2) frameLaw) ∧
    Tendsto (fun n => ∫ q,‖a n (framePoint q)-f (framePoint q)‖^2 ∂frameLaw) atTop (𝓝 0) := by
  obtain ⟨C,_,b⟩ := h.bound
  have l := frame_point_law.quasiMeasurePreserving.ae h.limit
  have c (n) : AEStronglyMeasurable (fun q => a n (framePoint q)) frameLaw :=
    ((h.cont n).measurable.comp frame_point_law.measurable).aestronglyMeasurable
  have m := aestronglyMeasurable_of_tendsto_ae atTop c l
  have d (n) : ∀ᵐ q ∂frameLaw,‖‖a n (framePoint q)-f (framePoint q)‖^2‖≤(C+C)^2 := by
    filter_upwards [frame_interior,l] with q hx u
    have v (j) := b j (framePoint q) ⟨hx.1.1.le,hx.1.2.le⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (v n) (le_of_tendsto' u.norm v))) 2
  have e (n) := ((c n).sub m).norm.pow 2
  refine ⟨fun n => (integrable_const ((C+C)^2)).mono' (e n) (d n),?_⟩
  rw [←integral_zero FrameSpace ℝ (μ:=frameLaw)]
  apply tendsto_integral_of_dominated_convergence (fun _ => (C+C)^2) e (integrable_const _) d
  filter_upwards [l] with q u
  simpa using (tendsto_sub_nhds_zero_iff.mpr u).norm.pow 2

private theorem add_errors {a b : ℕ → FrameSpace → ℝ}
    (h : (∀ n,Integrable (a n) frameLaw) ∧ Tendsto (fun n => ∫ q,a n q ∂frameLaw) atTop (𝓝 0))
    (v : (∀ n,Integrable (b n) frameLaw) ∧ Tendsto (fun n => ∫ q,b n q ∂frameLaw) atTop (𝓝 0)) :
    (∀ n,Integrable (fun q => a n q+b n q) frameLaw) ∧
    Tendsto (fun n => ∫ q,a n q+b n q ∂frameLaw) atTop (𝓝 0) := by
  refine ⟨fun n => (h.1 n).add (v.1 n),?_⟩
  simp_rw [integral_add (h.1 _) (v.1 _)]
  simpa only [add_zero] using h.2.add v.2

theorem ray_matrix_energy {a : ℕ → Sym} {f : Sym}
    (h : ∀ i j,RayEntryLimit (fun n x => a n x i j) (fun x => f x i j)) :
    (∀ n,Integrable (matrixEnergyDensity (fun x i j => a n x i j-f x i j)) frameLaw) ∧
    Tendsto (fun n => matrixSymbolEnergy (fun x i j => a n x i j-f x i j)) atTop (𝓝 0) := by
  have u (i j) := ray_entry_energy (h i j)
  unfold matrixSymbolEnergy matrixEnergyDensity
  simp only [Fintype.sum_bool]
  exact add_errors (add_errors (u true true) (u true false))
    (add_errors (u false true) (u false false))

end
end SlabHeat3D
