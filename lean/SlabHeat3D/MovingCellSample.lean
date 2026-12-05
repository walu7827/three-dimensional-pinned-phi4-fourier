import SlabHeat3D.CellSampleBound
import SlabHeat3D.FrameMassIntegral
import SlabHeat3D.MovingFrameGrid
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

theorem cube_sample_limit (hm : Tendsto m atTop atTop) {f : ℝ × ℝ × ℝ → ℂ} (hf : Continuous f)
    {x y z : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) (hz : z ∈ Ico (0:ℝ) 1) :
    Tendsto (fun n => cubeSample (cellIndex (n+1) x) (cellIndex (m n) y) (cellIndex (m n) z) f)
      atTop (𝓝 (f (x,y,z))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨δ,d,h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x:=(x,y,z))) (ε/2) (half_pos ep)
  have a := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
  have b := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hm)
  filter_upwards [a.eventually_lt_const d,b.eventually_lt_const d] with n hn hk
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self ep)
  unfold cubeSample
  apply mesh_difference_bound _ (by fun_prop)
  intro u hu
  apply mesh_difference_bound _ (by fun_prop)
  intro v hv
  apply mesh_difference_bound _ (by fun_prop)
  intro w hw
  rw [←dist_eq_norm]
  apply le_of_lt (h _)
  rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
  exact ⟨closed_cell_near hx hn hu,closed_cell_near hy hk hv,closed_cell_near hz hk hw⟩

theorem packet_sample_limit (hm : Tendsto m atTop atTop) {a : PacketPoint → ℂ} (ha : Continuous a) :
    ∀ᵐ q ∂frameLaw,∀ s,Tendsto (fun n => packetSample a (frameLabel n (m n) q s))
      atTop (𝓝 (a (branchPoint s q.1 q.2))) := by
  filter_upwards [frame_interior] with q h
  intro s
  have t : Continuous (a ∘ branchPoint s q.1) := by
    cases s <;> simp only [Function.comp_def,branchPoint,if_true,Bool.false_eq_true,if_false] <;> fun_prop
  simpa only [packetSample,frameLabel,cellFace,cellWave,RingEquiv.symm_apply_apply] using
    cube_sample_limit hm t (Ioo_subset_Ico_self h.1) h.2.1 h.2.2

end
end SlabHeat3D
