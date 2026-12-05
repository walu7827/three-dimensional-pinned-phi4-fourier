import SlabHeat3D.AxisRay
import SlabHeat3D.AxisPull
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

theorem axis_transport (p : 0<ν) (i : Option Bool) (s : Bool) {a : ℝ}
    (ha : 0≤a) (f : H) :
    axisPull i (rayTransport p s a f)=rayTransport p s a (axisPull i f) := by
  apply Lp.ext
  filter_upwards [frequency_regular,axis_pull_ae i (rayTransport p s a f),
    (axis_point_law i).quasiMeasurePreserving.ae (ray_transport_ae p s ha f),
    ray_transport_ae p s ha (axisPull i f),
    (slab_ray_law p ha s).quasiMeasurePreserving.ae (axis_pull_ae i f)] with x hx b c d e
  obtain ⟨u,v⟩ := axis_ray ν a s i hx
  simp only [Function.comp_apply] at b e
  rw [b,c,d,e,u,v]

theorem axis_zero_collision (p : 0<ν) (hl : 0<ℓ) (i : Option Bool) (t : ℝ) :
    axisPull i (zeroCollisionVector ν ℓ t)=axisSign i • zeroCollisionVector ν ℓ t := by
  apply Lp.ext
  filter_upwards [axis_pull_ae i (zeroCollisionVector ν ℓ t),
    (axis_point_law i).quasiMeasurePreserving.ae (zero_collision_vector_ae p ℓ t),
    Lp.coeFn_smul (axisSign i) (zeroCollisionVector ν ℓ t),
    zero_collision_vector_ae p ℓ t] with x a b c d
  simp only [Function.comp_apply] at a
  rw [a,b,c,Pi.smul_apply,d,smul_eq_mul]
  simp only [zeroCollisionStep,mul_div_cancel_left₀ _ hl.ne']
  exact axis_face_read ν ℓ i x false _

end
end SlabHeat3D
