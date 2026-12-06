import SlabHeat3D.ForwardClass
import SlabHeat3D.RaySectionIntegral
import SlabHeat3D.JointCollision
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν B : ℝ}
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)

/-- The actual propagated collision test, at w=ℓa, with X=x/ℓ. -/
def forwardCollision (p : 0<ν) (g : C(PacketPoint,ℂ)) (a : ℝ) : H :=
  jointCollision p (forwardClass ν g a)

theorem forward_collision_slice (p : 0<ν) (g : C(PacketPoint,ℂ)) {a : ℝ} (ha : 0≤a) :
    BarePositionAction ν p (forwardRay ν g a) (forwardCollision p g a) := by
  rw [joint_collision_iff p (forward_ray_mem p g ha)]
  exact congrArg (jointCollision p)
    (Lp.ext ((forward_class_ae p g ha).trans (forward_ray_mem p g ha).coeFn_toLp.symm))

theorem forward_collision_integrable (p : 0<ν) (B : ℝ) (g : C(PacketPoint,ℂ)) :
    IntegrableOn (forwardCollision p g) (Ioc 0 B) :=
  (jointCollision p).integrable_comp (forward_class_integrable p B g)

theorem forward_phase_integrable (p : 0<ν) (B η : ℝ) (g : C(PacketPoint,ℂ)) :
    IntegrableOn (fun a => portPhase η a • forwardClass ν g a) (Ioc 0 B) := by
  have i : Integrable (forwardClass ν g) (volume.restrict (Ioc 0 B)) := forward_class_integrable p B g
  exact i.bdd_smul 1 (phase_cont η).aestronglyMeasurable (ae_of_all _ fun a => (port_phase_unit η a).le)

/-- (113) in the joint space, with the same representative as the matrix limit. -/
theorem forward_class_fourier (p : 0<ν) (B η : ℝ) (g : C(PacketPoint,ℂ))
    (u : MemLp (reflectedBulkSymbol ν B η g) 2 μ) :
    u.toLp _=∫ a in Ioc 0 B,portPhase η a • forwardClass ν g a := by
  let F := fun q : ℝ × PacketPoint => portPhase η q.1*forwardRay ν g q.1 q.2
  have m : MemLp F 2 ((volume.restrict (Ioc 0 B)).prod μ) := by
    apply (forward_ray_joint p B g).mono
      (((phase_cont η).measurable.comp measurable_fst).mul (forward_ray_meas ν g)).aestronglyMeasurable
    exact ae_of_all _ fun q => by simp [port_phase_unit]
  apply ray_section_integral m (forward_phase_integrable p B η g) _ u (forward_ray_fourier ν B η g)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a h
  filter_upwards [Lp.coeFn_smul (portPhase η a) (forwardClass ν g a),
    forward_class_ae p g h.1.le] with x e v
  rw [e,Pi.smul_apply,v,smul_eq_mul]

/-- Apply the original slice operator under the time integral in (113).
This identifies every previously constructed collision read at frequency η. -/
theorem forward_collision_fourier (p : 0<ν) (hb : 0≤B) (η : ℝ) (g : C(PacketPoint,ℂ))
    {z : H} (h : BarePositionAction ν p (reflectedBulkSymbol ν B η g) z) :
    z=∫ a in Ioc 0 B,portPhase η a • forwardCollision p g a := by
  obtain ⟨_,_,_,t⟩ := bare_physical_position p
  obtain ⟨u,_⟩ := t B hb η g
  rw [(joint_collision_iff p u z).mp h,forward_class_fourier p B η g u,
    ←(jointCollision p).integral_comp_comm (forward_phase_integrable p B η g)]
  simp only [map_smul,forwardCollision]

end
end SlabHeat3D
