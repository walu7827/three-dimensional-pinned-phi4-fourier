import SlabHeat3D.Crossing232Balance
import SlabHeat3D.Crossing231Polar
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
variable {ν ℓ T : ℝ} (p : 0<ν) (hl : 0<ℓ)
local notation "ρ" => cellLaw.prod waveLaw
local notation "μ(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)

open private normal_neg_preserving from SlabHeat3D.FrameReflections
open private step_product_bound from SlabHeat3D.SourceSpacePair

theorem turn_law232 : MeasurePreserving turn232 ρ ρ :=
  (MeasurePreserving.id cellLaw).prod
    (normal_neg_preserving.prod (MeasurePreserving.id (waveHaar.prod waveHaar)))

include p hl in
/-- Apply the R1 boundary change of variables to a volume test with
the incoming and outgoing normals interchanged. -/
theorem green232 (T : ℝ) {f : PacketPoint → ℂ} (c : Continuous f) :
    Integrable (exitFlux ν ℓ (f ∘ turn232)) ((μ(T)).prod waveLaw) ∧
    (∫ q,exitFlux ν ℓ (f ∘ turn232) q ∂(μ(T)).prod waveLaw) =
      (ℓ:ℂ)*zeroCollisionPair ν ℓ T f := by
  have i := (response_test_mem (⟨_,c.comp turn_cont232⟩ : C(PacketPoint,ℂ))).integrable
    (by norm_num)
  obtain ⟨a,_,e⟩ := exit_green_integral p hl T (c.comp turn_cont232).measurable i
  refine ⟨a,e.trans (congrArg ((ℓ:ℂ)*·) ?_)⟩
  let G := fun x : PacketPoint => f x*zeroCollisionField ν ℓ (T,x)
  have m : Measurable G := c.measurable.mul
    ((zero_collision_meas p ℓ).comp (measurable_const.prodMk measurable_id))
  obtain ⟨K,b⟩ := packet_symbol_bounded c
  have ig : Integrable G ρ := Integrable.of_bound m.aestronglyMeasurable _ (step_product_bound p ℓ T b)
  have r : (∫ x,G (turn232 x) ∂ρ) = ∫ x,G x ∂ρ :=
    (integral_map turn_law232.aemeasurable m.aestronglyMeasurable).symm.trans
      (by rw [turn_law232.map_eq])
  refine Eq.trans ?_ (r.trans (integral_prod G ig))
  apply integral_congr_ae
  filter_upwards with x
  change forwardHistory ν ℓ (T,x)*f (turn232 x)=f (turn232 x)*
    zeroCollisionStep ν ℓ (ℓ*x.1) T (reflectNormal x.2)
  rw [zeroCollisionStep,mul_div_cancel_left₀ _ hl.ne',face_read_reverse,mul_comm]
  rfl

theorem ray_ae232 (p : 0<ν) (hl : 0<ℓ) (ht : 0≤T) :
    ∀ᵐ a ∂waveLaw, bathDensity ν (freeExit ν ℓ) (T,a) =
      exitFlux ν ℓ (storage231 ∘ turn232) (T,a)+
      ∫ t in Ioc 0 T,exitFlux ν ℓ (current231 ν ∘ turn232) (t,a)/(ℓ:ℂ) := by
  filter_upwards [exit_wave_regular] with a h
  rcases a with ⟨w,y,z⟩
  have e := ray_balance232 p hl y z (show Real.sin (normalAngle w)≠0 from h) ht
  rwa [normal_angle_coe] at e

end
end SlabHeat3D
