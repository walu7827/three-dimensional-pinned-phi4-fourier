import SlabHeat3D.SlabRayLaw
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν a : ℝ}
local notation "μ" => cellLaw.prod waveLaw

private theorem leg_time_near (d X k a : ℝ) (s : Bool)
    (h : rayPosition d X a s k (endpointLeg d X s k a) ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ t in 𝓝 a,endpointLeg d X s k t=endpointLeg d X s k a := by
  let j := endpointLeg d X s k a
  have e : rayGap d X a s k j ∈ Ioo (0:ℝ) 1 := by
    change firstSpan _ (rayGap d X a s k j) ∈ Ioo (0:ℝ) 1 at h
    unfold firstSpan at h
    split at h
    · exact ⟨by linarith [h.2],by linarith [h.1]⟩
    · exact h
  have c : Continuous (fun t => rayGap d X t s k j) := by unfold rayGap; fun_prop
  filter_upwards [c.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds e)] with t v
  change rayGap d X t s k j ∈ Ioo (0:ℝ) 1 at v
  unfold rayGap at v
  change ⌊normalTravel d k*t+1-firstSpan (firstWall s k) X⌋₊=j
  apply (Nat.floor_eq_iff (by linarith [v.2,Nat.cast_nonneg (α:=ℝ) j])).mpr
  constructor <;> linarith [v.1,v.2]

private theorem ray_time_at (ν : ℝ) (s : Bool) (g : BoundedContinuousFunction PacketPoint ℂ)
    (x : PacketPoint) (h : (slabRay ν s a x).1 ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (fun t => (rayEnergy ν s t x:ℂ)*g (slabRay ν s t x)) a := by
  rcases x with ⟨X,w,y,z⟩
  let k := normalAngle w
  let d := limitingNormalMass ν y z
  let j := endpointLeg d X s k a
  have v := leg_time_near d X k a s h
  have c : Continuous (fun t => rayEndpoint d X t s k j y z) := by
    unfold rayEndpoint rayPosition firstSpan rayGap
    split <;> fun_prop
  have t := ((continuous_const (y:=((wallReflectivity d k^j:ℝ):ℂ))).mul
    (g.continuous.comp c)).continuousAt (x:=a)
  apply t.congr
  filter_upwards [v] with b u
  change _=((wallReflectivity d k^endpointLeg d X s k b:ℝ):ℂ)*
    g (rayEndpoint d X b s k (endpointLeg d X s k b) y z)
  rw [u]
  rfl

/-- At each fixed time, the end lies in the open slab almost surely by
the ray law. Thus wall times do not create jumps in the L² evolution. -/
theorem ray_time_ae (p : 0<ν) (s : Bool) (a : ℝ) (g : BoundedContinuousFunction PacketPoint ℂ) :
    ∀ᵐ x ∂μ,ContinuousAt
      (fun t => (rayEnergy ν s (max t 0) x:ℂ)*g (slabRay ν s (max t 0) x)) a := by
  filter_upwards [(slab_ray_law p (le_max_right a 0) s).quasiMeasurePreserving.ae frequency_regular]
    with x h
  have c : ContinuousAt (fun t : ℝ => max t 0) a := (continuous_id'.max continuous_const).continuousAt
  exact ContinuousAt.comp (f:=fun t : ℝ => max t 0) (ray_time_at ν s g x h.1) c

end
end SlabHeat3D
