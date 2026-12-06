import SlabHeat3D.SlabTimePair
import SlabHeat3D.SlabVolterra
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ : ℝ}
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)

/-- The actual (I + K)hₙ − h₀ on the joint space. -/
theorem slab_weak_mem (p : 0<ν) (ℓ B : ℝ) {h : ℝ → H} (c : ContinuousOn h (Ici 0)) :
    MemLp (fun t => h t+slabVolterra p ℓ h t-zeroCollisionVector ν ℓ t)
      2 (volume.restrict (Ioc 0 (ℓ*B))) :=
  (slab_time_mem _ (c.add (slab_volterra_cont p ℓ c))).sub (zero_collision_vector_mem p ℓ B)

/-- R13 (116) with a product test, in the full joint space.
Both time classes come from the same actual functions as the physical read. -/
theorem slab_weak_pair (p : 0<ν) (hl : 0<ℓ) (B : ℝ) (f : C(PacketPoint,ℂ))
    {ψ : ℝ → ℂ} (cp : Continuous ψ) {h : ℝ → H} (c : ContinuousOn h (Ici 0)) :
    slabTimePair ((slab_product_mem (ℓ*B) cp f).toLp _) ((slab_weak_mem p ℓ B c).toLp _)=
      ∫ t in Ioc 0 (ℓ*B),ψ t*(((∫ x,f x*h t x ∂μ)-zeroCollisionPair ν ℓ t f)+
        (∫ w in Ioc 0 t,responsePair (forwardClass ν f (w/ℓ)) (jointCollision p (h (t-w))))) := by
  apply integral_congr_ae
  filter_upwards [(slab_product_mem (ℓ*B) cp f).coeFn_toLp,
    (slab_weak_mem p ℓ B c).coeFn_toLp] with t e v
  have b : (∫ x,f x*h t x ∂μ)=responsePair ((response_test_mem f).toLp _) (h t) := by
    apply integral_congr_ae
    filter_upwards [(response_test_mem f).coeFn_toLp] with x d
    rw [d]
  rw [e,v,response_pair_smul,b,zero_collision_vector_pair p,slab_volterra_pair p hl f c]
  simp only [response_pair_dual,map_sub,map_add]
  ring

end
end SlabHeat3D
