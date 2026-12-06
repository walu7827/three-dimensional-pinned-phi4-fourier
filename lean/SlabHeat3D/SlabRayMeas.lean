import SlabHeat3D.SlabRay
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {α : Type} [MeasurableSpace α] {x : α → PacketPoint} {a : α → ℝ}

private theorem wall_meas (s : Bool) : Measurable (firstWall s) := by
  have e : firstWall s=(fun k => if 0<waveSign s*Real.sin k then true else false) := by
    funext k
    simp [firstWall]
  rw [e]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul Real.measurable_sin))
    measurable_const measurable_const

private theorem span_meas {w : α → Bool} {v : α → ℝ} (u : Measurable w) (b : Measurable v) :
    Measurable (fun q => firstSpan (w q) (v q)) :=
  Measurable.ite (u (measurableSet_singleton true)) (measurable_const.sub b) b

private theorem angle_meas : Measurable normalAngle :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2*π) 0).measurable

private theorem mass_meas (ν : ℝ) (m : Measurable x) :
    Measurable (fun q => limitingNormalMass ν (x q).2.2.1 (x q).2.2.2) := by
  have c : Continuous (fun y : PacketPoint => limitingNormalMass ν y.2.2.1 y.2.2.2) := by
    unfold limitingNormalMass
    fun_prop
  exact c.measurable.comp m

private theorem travel_meas (ν : ℝ) (m : Measurable x) :
    Measurable (fun q => normalTravel (limitingNormalMass ν (x q).2.2.1 (x q).2.2.2)
      (normalAngle (x q).2.1)) := by
  have k := angle_meas.comp m.snd.fst
  exact k.sin.abs.div (((mass_meas ν m).add measurable_const).sub (measurable_const.mul k.cos)).sqrt

theorem ray_count_meas (ν : ℝ) (s : Bool) (t : Measurable a) (m : Measurable x) :
    Measurable (fun q => rayCount ν s (a q) (x q)) := by
  have b := span_meas ((wall_meas s).comp (angle_meas.comp m.snd.fst)) m.fst
  unfold rayCount endpointLeg
  exact ((((travel_meas ν m).mul t).add (measurable_const (a:=(1:ℝ)))).sub b).nat_floor

theorem ray_leg_meas (ν : ℝ) (s : Bool) (j : ℕ) (t : Measurable a) (m : Measurable x) :
    Measurable (fun q => rayLegMap ν s (a q) j (x q)) := by
  have k := angle_meas.comp m.snd.fst
  have w := (wall_meas s).comp k
  have b := span_meas w m.fst
  have mi : Measurable (fun v => imageWall v j) := measurable_of_countable _
  have mx := span_meas (mi.comp w)
    ((b.add (measurable_const (a:=(j:ℝ)))).sub ((travel_meas ν m).mul t))
  have my : Measurable (fun q => (((-1:ℝ)^j*normalAngle (x q).2.1:ℝ):WaveCircle)) :=
    AddCircle.measurable_mk'.comp ((measurable_const (a:=(-1:ℝ)^j)).mul k)
  unfold rayLegMap rayEndpoint rayPosition rayGap
  exact mx.prodMk (my.prodMk m.snd.snd)

private theorem select_ray {j : α → ℕ} (mj : Measurable j) (F : ℕ → α → PacketPoint)
    (m : ∀ i,Measurable (F i)) : Measurable (fun q => F (j q) q) := by
  have c : Measurable (Function.uncurry F) := measurable_from_prod_countable_right m
  exact c.comp (mj.prodMk measurable_id)

theorem slab_ray_meas (ν : ℝ) (s : Bool) (t : Measurable a) (m : Measurable x) :
    Measurable (fun q => slabRay ν s (a q) (x q)) := by
  let F := fun j q => rayLegMap ν s (a q) j (x q)
  exact select_ray (ray_count_meas ν s t m) F (fun j => ray_leg_meas ν s j t m)

theorem ray_energy_meas (ν : ℝ) (s : Bool) (t : Measurable a) (m : Measurable x) :
    Measurable (fun q => rayEnergy ν s (a q) (x q)) := by
  have k := angle_meas.comp m.snd.fst
  have b := (((mass_meas ν m).add (measurable_const (a:=(2:ℝ)))).sub
    ((measurable_const (a:=(2:ℝ))).mul k.cos)).sqrt
  have c := ((measurable_const (a:=(1:ℝ))).sub k.cos).pow_const 2
  have r := (c.add ((b.sub k.sin.abs).pow_const 2)).div (c.add ((b.add k.sin.abs).pow_const 2))
  exact r.pow (ray_count_meas ν s t m)

end
end SlabHeat3D
