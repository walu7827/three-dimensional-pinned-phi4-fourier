import SlabHeat3D.PhysicalForwardReturn
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν : ℝ}
local notation "μ" => cellLaw.prod waveLaw

/-- The accumulated backward impacts of R13 §2, at x=ℓX. -/
def zeroCollisionField (ν ℓ : ℝ) (q : ℝ × PacketPoint) :=
  zeroCollisionStep ν ℓ (ℓ*q.2.1) q.1 q.2.2

theorem zero_collision_meas (p : 0<ν) (ℓ : ℝ) : Measurable (zeroCollisionField ν ℓ) :=
  face_read_measurable p ℓ ((measurable_const.mul measurable_snd.fst).div_const _)
    measurable_snd.snd false (F:=fun z t => hitBy t z.1)
    (hit_by_measurable.comp (measurable_snd.prodMk measurable_fst.fst))
    (fun _ _ => hit_by_bound _ _)

theorem zero_collision_bound (p : 0<ν) (ℓ : ℝ) (q : ℝ × PacketPoint) :
    ‖zeroCollisionField ν ℓ q‖≤1/2 :=
  face_read_bound p _ _ _ _ (fun t => hit_by_bound t q.1)

def zeroCollisionVector (ν ℓ : ℝ) := raySection μ (zeroCollisionField ν ℓ)

theorem zero_collision_vector_ae (p : 0<ν) (ℓ t : ℝ) :
    ⇑(zeroCollisionVector ν ℓ t) =ᵐ[μ] fun x => zeroCollisionStep ν ℓ (ℓ*x.1) t x.2 := by
  have u : MemLp (fun x => zeroCollisionField ν ℓ (t,x)) 2 μ :=
    MemLp.of_bound ((zero_collision_meas p ℓ).comp (measurable_const.prodMk
      measurable_id)).aestronglyMeasurable (1/2) (ae_of_all _ fun x => zero_collision_bound p ℓ (t,x))
  unfold zeroCollisionVector raySection
  rw [dif_pos u]
  exact u.coeFn_toLp

theorem zero_collision_vector_mem (p : 0<ν) (ℓ B : ℝ) :
    MemLp (zeroCollisionVector ν ℓ) 2 (volume.restrict (Ioc 0 (ℓ*B))) := by
  have m : MemLp (zeroCollisionField ν ℓ) 2 ((volume.restrict (Ioc 0 (ℓ*B))).prod μ) :=
    MemLp.of_bound (zero_collision_meas p ℓ).aestronglyMeasurable (1/2)
      (ae_of_all _ (zero_collision_bound p ℓ))
  exact ray_section_mem m

theorem zero_collision_vector_pair (p : 0<ν) (ℓ t : ℝ) (f : C(PacketPoint,ℂ)) :
    zeroCollisionPair ν ℓ t f=responsePair ((response_test_mem f).toLp _) (zeroCollisionVector ν ℓ t) := by
  have u := zero_collision_vector_ae p ℓ t
  have i := (response_test_mem f).integrable_mul ((Lp.memLp _).ae_eq u)
  unfold responsePair
  refine (integral_prod _ i).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [(response_test_mem f).coeFn_toLp,u] with x b e
  rw [b,e]
  rfl

end
end SlabHeat3D
