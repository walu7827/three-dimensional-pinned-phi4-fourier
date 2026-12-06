import SlabHeat3D.RayShortOutput
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

local notation "μ" => cellLaw.prod waveLaw

theorem ray_face_input {ν : ℝ} (hν : 0<ν) (ℓ η L : ℝ) :
    RayMatrixLimit L (fun n _ x => slabSymbol (faceFejer ν ℓ η ℓ n) x)
      (fun _ x => polarSymbol (faceImpactSymbol ν ℓ η ℓ x)) := by
  intro i j
  refine ⟨fun n => (slab_symbol_continuous _ i j).comp continuous_snd,
    ⟨1,zero_le_one,fun n _ _ x _ => face_fejer_bound hν ℓ η ℓ n x i j⟩,?_⟩
  have b : ∀ᵐ x ∂μ,ContinuousAt (faceMatrixEntry ν ℓ η ℓ i j) x := by
    rw [←frame_point_law.map_eq,ae_map_iff frame_point_law.measurable.aemeasurable
      (measurableSet_of_continuousAt _)]
    exact face_matrix_regular hν ℓ η ℓ i j
  filter_upwards [b,Measure.quasiMeasurePreserving_fst.ae ray_cell_interior] with x c hx
  intro _ _
  simp_rw [face_fejer_value hν]
  exact frame_mean_limit zero_le_one (face_matrix_bound hν ℓ η ℓ i j)
    (face_entry_measurable hν ℓ η ℓ i j) hx c

/-- Transfer the existing frame limits on the regular set. No assertion
about the original reflected symbol on grazing rays is needed. -/
theorem ray_bulk_input {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) (η L : ℝ) (f : C(PacketPoint,ℂ)) :
    RayMatrixLimit L (fun n _ x => slabSymbol (bulkFejer ν B η f n) x)
      (fun _ x => branchMatrix (reflectedBulkSymbol ν B η f) x) := by
  classical
  obtain ⟨G,b⟩ := packet_symbol_bounded f.continuous
  obtain ⟨u,v⟩ := bulk_fejer_comparison hν η hb (abs_nonneg G)
    (fun x hx => (b x hx).trans (le_abs_self G)) f.continuous
  intro i j
  let a := fun n x => slabSymbol (bulkFejer ν B η f n) x i j
  let d := fun x => branchMatrix (reflectedBulkSymbol ν B η f) x i j
  have c : ContinuousOn d bulkRegular := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    simp only [d,branchMatrix,polarSymbol,Fintype.sum_bool]
    exact (((bulk_branch_cont hν η B f.continuous hx true).mul continuousAt_const).mul continuousAt_const).add
      (((bulk_branch_cont hν η B f.continuous hx false).mul continuousAt_const).mul continuousAt_const)
  let e := bulkRegular.piecewise d (fun _ => 0)
  have m : Measurable e := c.measurable_piecewise continuousOn_const bulk_regular_open.measurableSet
  have ca (n) : Continuous (a n) := slab_symbol_continuous _ _ _
  refine ⟨fun n => (ca n).comp continuous_snd,⟨2*(B*|G|),by positivity,fun n _ _ x _ => u n x i j⟩,?_⟩
  have reg : ∀ᵐ x ∂μ,x ∈ bulkRegular := by
    rw [←frame_point_law.map_eq,ae_map_iff (p:=fun x => x ∈ bulkRegular) frame_point_law.measurable.aemeasurable
      bulk_regular_open.measurableSet]
    exact bulk_regular_ae
  have lim : ∀ᵐ x ∂μ,Tendsto (fun n => a n x-e x) atTop (𝓝 0) := by
    have ms : MeasurableSet {x | Tendsto (fun n => a n x-e x) atTop (𝓝 0)} :=
      measurableSet_tendsto _ (fun n => (ca n).measurable.sub m)
    rw [←frame_point_law.map_eq,ae_map_iff frame_point_law.measurable.aemeasurable ms]
    filter_upwards [bulk_regular_ae,v] with q h l
    rw [show e (framePoint q)=d (framePoint q) from Set.piecewise_eq_of_mem _ _ _ h]
    exact tendsto_sub_nhds_zero_iff.mpr (l i j)
  filter_upwards [reg,lim] with x hx l
  rw [show e x=d x from Set.piecewise_eq_of_mem _ _ _ hx] at l
  exact fun _ _ => tendsto_sub_nhds_zero_iff.mp l

end
end SlabHeat3D
