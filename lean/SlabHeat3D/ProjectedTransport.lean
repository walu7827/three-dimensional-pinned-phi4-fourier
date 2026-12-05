import SlabHeat3D.SlabProjection
import SlabHeat3D.AxisTransport
import SlabHeat3D.AxisCollision
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "K" => Lp ℂ 2 waveLaw
variable {ν ℓ : ℝ}

private theorem projection_commutes (A : H →L[ℂ] H)
    (e : ∀ i f,axisPull i (A f)=A (axisPull i f)) (f : H) :
    slabParity.starProjection (A f)=A (slabParity.starProjection f) := by
  have a (i) (g : H) : axisPart i (A g)=A (axisPart i g) := by
    rw [axis_part_apply,axis_part_apply,e,map_smul,map_add,map_smul]
  rw [slab_projection_formula,slab_projection_formula,a,a,a]

theorem project_collision (p : 0<ν) (f : H) :
    slabParity.starProjection (jointCollision p f)=jointCollision p (slabParity.starProjection f) :=
  projection_commutes _ (axis_joint_collision p) f

theorem project_transport (p : 0<ν) (s : Bool) {a : ℝ} (ha : 0≤a) (f : H) :
    slabParity.starProjection (rayTransport p s a f)=rayTransport p s a (slabParity.starProjection f) :=
  projection_commutes _ (fun i => axis_transport p i s ha) f

theorem project_zero_collision (p : 0<ν) (hl : 0<ℓ) (t : ℝ) :
    slabParity.starProjection (zeroCollisionVector ν ℓ t)=zeroCollisionVector ν ℓ t :=
  Submodule.starProjection_eq_self_iff.mpr ((mem_slab_parity _).mpr
    (fun i => axis_zero_collision p hl i t))

theorem project_volterra (p : 0<ν) (hl : 0<ℓ) {h : ℝ → H}
    (c : ContinuousOn h (Ici 0)) (t : ℝ) :
    slabParity.starProjection (slabVolterra p ℓ h t)=
      slabVolterra p ℓ (slabParity.starProjection ∘ h) t := by
  unfold slabVolterra
  rw [←slabParity.starProjection.integral_comp_comm (slab_volterra_integrable p ℓ c t)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  rw [project_transport p false (div_nonneg hw.1.le hl.le),project_collision]
  rfl

theorem project_weak_vector (p : 0<ν) (hl : 0<ℓ) {h : ℝ → H}
    (c : ContinuousOn h (Ici 0)) (t : ℝ) :
    slabParity.starProjection (h t+slabVolterra p ℓ h t-zeroCollisionVector ν ℓ t)=
      slabParity.starProjection (h t)+slabVolterra p ℓ (slabParity.starProjection ∘ h) t-
        zeroCollisionVector ν ℓ t := by
  rw [map_sub,map_add,project_volterra p hl c,project_zero_collision p hl]

end
end SlabHeat3D
