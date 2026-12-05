import SlabHeat3D.PhysicalResponseReturn
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

def normalAngle (w : WaveCircle) : ℝ := (AddCircle.measurableEquivIco (2*π) 0 w).val

theorem normal_angle_coe (w : WaveCircle) : (normalAngle w : WaveCircle)=w :=
  (AddCircle.measurableEquivIco (2*π) 0).symm_apply_apply w

/-- The actual V₀(ℓa)g of (113), evaluated at X=x/ℓ. The outgoing
leg is used at a hit, as in the original matrix limit. -/
def forwardRay (ν : ℝ) (g : C(PacketPoint,ℂ)) (a : ℝ) (x : PacketPoint) :=
  endpointSignal ν g x.1 (normalAngle x.2.1) x.2.2.1 x.2.2.2 true a

theorem forward_ray_fourier (ν B η : ℝ) (g : C(PacketPoint,ℂ)) (x : PacketPoint) :
    reflectedBulkSymbol ν B η g x=∫ a in Ioc 0 B,portPhase η a*forwardRay ν g a x := by
  rcases x with ⟨X,w,y,z⟩
  have h := reflected_bulk_branch ν B η g X (normalAngle w) y z true
  rw [normal_angle_coe] at h
  exact h

private theorem forward_wall_meas : Measurable (firstWall true) := by
  have e : firstWall true=(fun k => if 0<waveSign true*Real.sin k then true else false) := by
    funext k
    simp [firstWall]
  rw [e]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul Real.measurable_sin))
    measurable_const measurable_const

private theorem forward_span_meas {α : Type} [MeasurableSpace α] {w : α → Bool} {x : α → ℝ}
    (u : Measurable w) (v : Measurable x) : Measurable (fun q => firstSpan (w q) (x q)) :=
  Measurable.ite (u (measurableSet_singleton true)) (measurable_const.sub v) v

local notation "T" => ℝ × PacketPoint

private theorem forward_travel_meas {d k : T → ℝ} (md : Measurable d) (mk : Measurable k) :
    Measurable (fun q => normalTravel (d q) (k q)*q.1) :=
  (mk.sin.abs.div ((md.add measurable_const).sub (measurable_const.mul mk.cos)).sqrt).mul measurable_fst

private theorem forward_weight_meas {d k : T → ℝ} (md : Measurable d) (mk : Measurable k) :
    Measurable (fun q => wallReflectivity (d q) (k q)) := by
  have b : Measurable (fun q => bandFrequency (d q) (k q)) :=
    ((md.add measurable_const).sub (measurable_const.mul mk.cos)).sqrt
  have c := ((measurable_const (a:=(1:ℝ))).sub mk.cos).pow_const 2
  exact (c.add ((b.sub mk.sin.abs).pow_const 2)).div (c.add ((b.add mk.sin.abs).pow_const 2))

private theorem forward_endpoint_meas {d k : T → ℝ} (md : Measurable d) (mk : Measurable k)
    (i : ℕ) : Measurable (fun q => rayEndpoint (d q) q.2.1 q.1 true (k q) i
      q.2.2.2.1 q.2.2.2.2) := by
  have mw := forward_wall_meas.comp mk
  have ms := forward_span_meas mw measurable_snd.fst
  have mi : Measurable (fun b => imageWall b i) := measurable_of_countable _
  have mx := forward_span_meas (mi.comp mw) ((ms.add (measurable_const (a:=(i:ℝ)))).sub
    (forward_travel_meas md mk))
  have my : Measurable (fun q => (((-1:ℝ)^i*k q:ℝ):WaveCircle)) :=
    AddCircle.measurable_mk'.comp ((measurable_const (a:=(-1:ℝ)^i)).mul mk)
  unfold rayEndpoint rayPosition rayGap
  exact mx.prodMk (my.prodMk measurable_snd.snd.snd)

private theorem forward_leg_meas {d k : T → ℝ} (md : Measurable d) (mk : Measurable k) :
    Measurable (fun q => endpointLeg (d q) q.2.1 true (k q) q.1) := by
  have ms := forward_span_meas (forward_wall_meas.comp mk) measurable_snd.fst
  unfold endpointLeg
  exact (((forward_travel_meas md mk).add (measurable_const (a:=(1:ℝ)))).sub ms).nat_floor

private theorem read_leg {j : T → ℕ} (mj : Measurable j) (F : ℕ → T → ℂ)
    (m : ∀ i,Measurable (F i)) : Measurable (fun q => F (j q) q) := by
  have v : Measurable (Function.uncurry F) := measurable_from_prod_countable_right m
  exact v.comp (mj.prodMk measurable_id)

theorem forward_ray_meas (ν : ℝ) (g : C(PacketPoint,ℂ)) :
    Measurable (Function.uncurry (forwardRay ν g)) := by
  let k := fun q : ℝ × PacketPoint => normalAngle q.2.2.1
  let d := fun q : ℝ × PacketPoint => limitingNormalMass ν q.2.2.2.1 q.2.2.2.2
  have mk : Measurable k := measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (2*π) 0).measurable.comp measurable_snd.snd.fst)
  have md : Measurable d := by
    apply Continuous.measurable
    unfold d limitingNormalMass
    fun_prop
  unfold Function.uncurry forwardRay endpointSignal
  simp only [branchAmplitude,if_true]
  let F := fun i : ℕ => fun q : ℝ × PacketPoint =>
    ((wallReflectivity (d q) (k q)^i : ℝ):ℂ)*
      g (rayEndpoint (d q) q.2.1 q.1 true (k q) i q.2.2.2.1 q.2.2.2.2)
  have m (i : ℕ) : Measurable (F i) := by
    unfold F
    apply Measurable.mul
    · exact Complex.continuous_ofReal.measurable.comp ((forward_weight_meas md mk).pow_const i)
    · exact g.continuous.measurable.comp (forward_endpoint_meas md mk i)
  exact read_leg (forward_leg_meas md mk) F m

end
end SlabHeat3D
