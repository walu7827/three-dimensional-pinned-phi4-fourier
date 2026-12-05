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
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)

/-- The homogeneous reflected transport acts by the backward ray.
The forward sign reads the endpoint test. For negative arguments
we use the value at zero elapsed time. -/
def rayValue (ν : ℝ) (s : Bool) (a : ℝ) (f : H) (x : PacketPoint) :=
  (rayEnergy ν s (max a 0) x:ℂ)*f (slabRay ν s (max a 0) x)

theorem ray_value_bound (p : 0<ν) (s : Bool) (a : ℝ) (f : H) {x : PacketPoint}
    (hx : x ∈ bulkRegular) :
    ‖rayValue ν s a f x‖≤‖f (slabRay ν s (max a 0) x)‖ := by
  have e := (slab_ray_bounds p (le_max_right a 0) s hx).2
  rw [rayValue,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg e.1]
  exact mul_le_of_le_one_left (norm_nonneg _) e.2

theorem ray_value_mem (p : 0<ν) (s : Bool) (a : ℝ) (f : H) :
    MemLp (rayValue ν s a f) 2 μ := by
  have m := slab_ray_law p (le_max_right a 0) s
  have v := (Lp.memLp f).comp_measurePreserving m
  have c : Measurable (rayEnergy ν s (max a 0)) :=
    ray_energy_meas ν s measurable_const measurable_id
  exact v.mono ((Complex.continuous_ofReal.measurable.comp c).aestronglyMeasurable.mul
    v.aestronglyMeasurable) (frequency_regular.mono fun _ => ray_value_bound p s a f)

def weightedRayClass (p : 0<ν) (s : Bool) (a : ℝ) (f : H) : H :=
  (ray_value_mem p s a f).toLp _

theorem weighted_ray_class_ae (p : 0<ν) (s : Bool) (a : ℝ) (f : H) :
    ⇑(weightedRayClass p s a f) =ᵐ[μ] rayValue ν s a f :=
  (ray_value_mem p s a f).coeFn_toLp

theorem weighted_ray_class_norm (p : 0<ν) (s : Bool) (a : ℝ) (f : H) :
    ‖weightedRayClass p s a f‖≤‖f‖ := by
  have m := slab_ray_law p (le_max_right a 0) s
  rw [←Lp.norm_compMeasurePreserving f m]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [frequency_regular,weighted_ray_class_ae p s a f,Lp.coeFn_compMeasurePreserving f m] with x h e v
  rw [e,v]
  exact ray_value_bound p s a f h

def rayTransport (p : 0<ν) (s : Bool) (a : ℝ) : H →L[ℂ] H :=
  let m := slab_ray_law p (le_max_right a 0) s
  let L : H →ₗ[ℂ] H := {
    toFun := weightedRayClass p s a
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [weighted_ray_class_ae p s a (f+g),weighted_ray_class_ae p s a f,weighted_ray_class_ae p s a g,
        Lp.coeFn_add (weightedRayClass p s a f) (weightedRayClass p s a g),
        m.quasiMeasurePreserving.ae (Lp.coeFn_add f g)] with x h i j e v
      simp only [h,e,Pi.add_apply,i,j,rayValue,v,mul_add]
    map_smul' := by
      intro r f
      apply Lp.ext
      filter_upwards [weighted_ray_class_ae p s a (r • f),weighted_ray_class_ae p s a f,
        Lp.coeFn_smul r (weightedRayClass p s a f),m.quasiMeasurePreserving.ae (Lp.coeFn_smul r f)]
        with x h i e v
      simp only [RingHom.id_apply,h,e,Pi.smul_apply,i,rayValue,v,smul_eq_mul]
      ring }
  L.mkContinuous 1 (fun f => by rw [one_mul]; exact weighted_ray_class_norm p s a f)

theorem ray_transport_ae (p : 0<ν) (s : Bool) (ha : 0≤a) (f : H) :
    ⇑(rayTransport p s a f) =ᵐ[μ] fun x => (rayEnergy ν s a x:ℂ)*f (slabRay ν s a x) := by
  refine (weighted_ray_class_ae p s a f).trans (ae_of_all _ fun x => ?_)
  rw [rayValue,max_eq_left ha]

theorem ray_transport_norm (p : 0<ν) (s : Bool) (a : ℝ) :
    ‖rayTransport p s a‖≤1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => by
    rw [one_mul]; exact weighted_ray_class_norm p s a f)

end
end SlabHeat3D
