import SlabHeat3D.FrameGrid
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

theorem cell_centre_limit {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    Tendsto (fun n : ℕ => ((cellIndex (n+1) x).val:ℝ)/n) atTop (𝓝 x) := by
  have h := (cell_left_limit (tendsto_add_atTop_nat 1) hx).mul packet_layers_ratio
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  push_cast
  field_simp

theorem cell_angle_limit {m : ℕ → ℕ} [∀ n,NeZero (m n)] (hm : Tendsto m atTop atTop)
    {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    Tendsto (fun n => gridAngle (cellWave (m n) x)) atTop (𝓝 (unitAngle x)) := by
  have e (d : ℕ) [NeZero d] (i : Fin d) : (ZMod.finEquiv d i).val=i.val := by
    cases d with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ => rfl
  simp only [gridAngle,cellWave,e]
  exact (unit_angle_cont.tendsto x).comp (cell_left_limit hm hx)

theorem frame_interior : ∀ᵐ q ∂frameLaw,
    q.2.1 ∈ Ioo (0:ℝ) 1 ∧ q.2.2.1 ∈ Ico (0:ℝ) 1 ∧ q.2.2.2 ∈ Ico (0:ℝ) 1 := by
  have h : ∀ᵐ x ∂cellLaw,x ∈ Ioo (0:ℝ) 1 := by
    rw [cellLaw,←Measure.restrict_congr_set Ioo_ae_eq_Ico]
    exact ae_restrict_mem measurableSet_Ioo
  have t : ∀ᵐ x ∂cellLaw,x ∈ Ico (0:ℝ) 1 := ae_restrict_mem measurableSet_Ico
  have a : ∀ᵐ w ∂cellLaw.prod cellLaw,w.1 ∈ Ico (0:ℝ) 1 ∧ w.2 ∈ Ico (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae t).and (Measure.quasiMeasurePreserving_snd.ae t)
  have c : ∀ᵐ w ∂cellLaw.prod (cellLaw.prod cellLaw),
      w.1 ∈ Ioo (0:ℝ) 1 ∧ w.2.1 ∈ Ico (0:ℝ) 1 ∧ w.2.2 ∈ Ico (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae a)
  exact Measure.quasiMeasurePreserving_snd.ae c

theorem frame_grid_limit {m : ℕ → ℕ} [∀ n,NeZero (m n)] (hm : Tendsto m atTop atTop) :
    ∀ᵐ q ∂frameLaw,q.2.1 ∈ Ioo (0:ℝ) 1 ∧
      Tendsto (fun n : ℕ => ((cellIndex (n+1) q.2.1).val:ℝ)/n) atTop (𝓝 q.2.1) ∧
      Tendsto (fun n => gridAngle (cellFace (m n) q).1) atTop (𝓝 (unitAngle q.2.2.1)) ∧
      Tendsto (fun n => gridAngle (cellFace (m n) q).2) atTop (𝓝 (unitAngle q.2.2.2)) := by
  filter_upwards [frame_interior] with q h
  exact ⟨h.1,cell_centre_limit ⟨h.1.1.le,h.1.2⟩,
    cell_angle_limit hm h.2.1,cell_angle_limit hm h.2.2⟩

end
end SlabHeat3D
