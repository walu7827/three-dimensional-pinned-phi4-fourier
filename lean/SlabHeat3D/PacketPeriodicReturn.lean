import SlabHeat3D.ShortPeriodicLimit
import SlabHeat3D.SmoothBulkApproximation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix SchwartzMap
variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop)
include scale hm

/-- R13 (115) with the original reflected packet input and its full source. -/
theorem packet_periodic_return {B L : ℝ} (hb : 0≤B) (p : 0≤L) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    ∀ r : ℝ,0<r → ∀ᶠ j in atTop,∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      let H := hartreeEnergyRoot n (m n) hν zero_le_one (he n) s
      shortTestGap H ν (ε n) B L (η/n)
        (bulkHessian H (packetHessian (wrappedWindow g n) f) B (η/n))
        (slabQuantize (bulkFejer ν B η f j))<r := by
  intro r rp
  apply short_periodic_tail hν he scale (B:=B) (L:=L) (η:=η)
    (fun n H => bulkHessian H (packetHessian (wrappedWindow g n) f) B (η/n))
    (fun j _ => slabQuantize (bulkFejer ν B η f j))
  intro e a s t
  let H := fun n => hartreeEnergyRoot n (m n) hν zero_le_one (a n) (s n)
  obtain ⟨C,b⟩ := packet_symbol_bounded f.continuous
  refine short_periodic_limit hν a s t hb p η
    (fun n => bulkHessian (H n) (packetHessian (wrappedWindow g n) f) B (η/n))
    (bulkFejer ν B η f) (mul_nonneg hb (abs_nonneg C)) ?_
    (fun j => (smooth_bulk_hs hν a s t hm g hg f hf hb η (bulkFejer ν B η f j)).2.sqrt)
    ?_ r rp
  · filter_upwards [wrapped_unit g hg,eventually_gt_atTop 0] with n u hn
    exact bulk_hessian_bound hν zero_le_one (a n) hn (s n) hb (abs_nonneg C)
      (packet_hessian_bound u f.continuous (abs_nonneg C)
        (fun x hx => (b x hx).trans (le_abs_self C))) _
  · simpa only [Real.sqrt_zero] using (smooth_bulk_approximation hν a s t hm g hg f hf hb η).1.sqrt

end
end SlabHeat3D
