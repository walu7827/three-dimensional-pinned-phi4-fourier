import SlabHeat3D.RayTransport
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν a : ℝ}
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)

/-- The bilinear exchange used in (116). Reverse the same path,
including its full product of energy reflection factors. -/
theorem ray_transport_exchange (p : 0<ν) (ha : 0≤a) (f g : H) :
    responsePair (rayTransport p true a f) g=responsePair f (rayTransport p false a g) := by
  have m := slab_ray_law p ha true
  unfold responsePair
  refine Eq.trans ?_ (m.hasLaw.integral_comp
    ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable (rayTransport p false a g))))
  apply integral_congr_ae
  filter_upwards [frequency_regular,ray_transport_ae p true ha f,
    m.quasiMeasurePreserving.ae (ray_transport_ae p false ha g)] with x hx u v
  obtain ⟨_,r,b⟩ := slab_ray_reverse ν a true hx
  change slabRay ν false a (slabRay ν true a x)=x at r
  change rayEnergy ν false a (slabRay ν true a x)=_ at b
  simp only [Function.comp_apply,u,v,r,b]
  ring

/-- R13 §2, V₀(w)=U₀(w)*, here at a=w/ℓ. The energy weights are real. -/
theorem ray_transport_adjoint (p : 0<ν) (ha : 0≤a) :
    (rayTransport p false a).adjoint=rayTransport p true a := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def]
  have m := slab_ray_law p ha true
  refine (m.hasLaw.integral_comp
    ((Lp.aestronglyMeasurable f).inner (𝕜:=ℂ)
      (Lp.aestronglyMeasurable (rayTransport p false a g)))).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [frequency_regular,ray_transport_ae p true ha f,
    m.quasiMeasurePreserving.ae (ray_transport_ae p false ha g)] with x hx u v
  obtain ⟨_,r,b⟩ := slab_ray_reverse ν a true hx
  change slabRay ν false a (slabRay ν true a x)=x at r
  change rayEnergy ν false a (slabRay ν true a x)=_ at b
  simp only [Function.comp_apply,u,v,r,b,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

theorem forward_class_transport (p : 0<ν) (ha : 0≤a) (f : C(PacketPoint,ℂ)) :
    forwardClass ν f a=rayTransport p true a ((response_test_mem f).toLp _) := by
  apply Lp.ext
  filter_upwards [forward_class_ae p f ha,ray_transport_ae p true ha ((response_test_mem f).toLp _),
    (slab_ray_law p ha true).quasiMeasurePreserving.ae (response_test_mem f).coeFn_toLp] with x e t u
  rw [e,t,u,forward_ray_eq]

end
end SlabHeat3D
