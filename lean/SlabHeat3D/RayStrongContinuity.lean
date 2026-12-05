import SlabHeat3D.RayTimeBounded
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν : ℝ}
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)

private theorem ray_distance (p : 0<ν) (s : Bool) (t : ℝ) (f g : H) :
    dist (rayTransport p s t f) (rayTransport p s t g)≤dist f g := by
  rw [dist_eq_norm_sub,dist_eq_norm_sub,←map_sub]
  exact weighted_ray_class_norm p s t _

/-- Strong continuity of the weighted ray, with the value at zero
used to extend time to the negative half line. -/
theorem ray_transport_cont (p : 0<ν) (s : Bool) (f : H) :
    Continuous (fun a => rayTransport p s a f) := by
  have d := BoundedContinuousFunction.toLp_denseRange ℂ (cellLaw.prod waveLaw)
    (p:=2) ℂ (by norm_num)
  obtain ⟨u,h,t⟩ := mem_closure_iff_seq_limit.mp (d f)
  have v : TendstoUniformly (fun n a => rayTransport p s a (u n))
      (fun a => rayTransport p s a f) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε ep
    filter_upwards [Metric.tendsto_nhds.mp t ε ep] with n b
    exact fun a => (ray_distance p s a _ _).trans_lt ((dist_comm _ _).trans_lt b)
  apply v.continuous
  apply Eventually.frequently
  exact Eventually.of_forall fun n => by
    obtain ⟨g,e⟩ := h n
    rw [←e]
    exact bounded_ray_cont p s g

theorem ray_transport_joint (p : 0<ν) (s : Bool) :
    Continuous (fun q : ℝ × H => rayTransport p s q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have c := ((ray_transport_cont p s q.2).comp continuous_fst).continuousAt (x:=q)
  filter_upwards [Metric.tendsto_nhds.mp c _ (half_pos ep),
    Metric.tendsto_nhds.mp (continuous_snd.continuousAt (x:=q)) _ (half_pos ep)] with y t u
  exact (dist_triangle _ (rayTransport p s y.1 q.2) _).trans_lt
    ((add_lt_add ((ray_distance p s y.1 y.2 q.2).trans_lt u) t).trans_eq (add_halves ε))

end
end SlabHeat3D
