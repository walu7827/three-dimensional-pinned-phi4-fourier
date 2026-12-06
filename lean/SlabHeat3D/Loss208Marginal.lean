import SlabHeat3D.Loss208Uniform
import SlabHeat3D.Loss208Limit
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
local notation "ρ" => (regularResonance ν p : Measure FreeWaves)
variable {f : SlabWave → ℂ}

include p in
theorem loss_both208 (k : SlabWave) (s : Bool) : -(d206 ν k s).re=loss208 ν k :=
  Complex.ofReal_injective ((loss_time208 p k s).trans (loss_time208 p k true).symm)

include p in
/-- R23 (208) as equality against every continuous outer test. The
regular measure is the R6 limit, with no mass added at critical points. -/
theorem r23_208 (c : Continuous f) :
    (∫ k,f k*(loss208 ν k:ℂ) ∂waveLaw)=
      9*(π:ℂ)/8*(∫ k,marginal208 ν f k ∂ρ) := by
  have a := c.integrable_of_hasCompactSupport (μ:=waveLaw) (HasCompactSupport.of_compactSpace _)
  have b : Integrable (fun k => f k*(loss208 ν k:ℂ)) waveLaw :=
    (c.mul (Complex.continuous_ofReal.comp (loss_cont208 p))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨e,t,h⟩ := uniform208 p
  refine tendsto_nhds_unique (f:=fun u => ∫ k,f k*damp208 ν u k ∂waveLaw)
    (l:=𝓝[>] 0) ?_ ((width_limit208 p c).congr' ?_)
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have q := t.const_mul (∫ k,‖f k‖ ∂waveLaw)
    rw [mul_zero] at q
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ q
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0<u)
    rw [←integral_sub (damp_test208 p c hu).1 b,←integral_mul_const]
    refine norm_integral_le_of_norm_le (a.norm.mul_const _) (Eventually.of_forall fun k => ?_)
    rw [←mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (h u hu k) (norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (eight_width208 p c hu).symm

end
end SlabHeat3D.EulerSum
