import SlabHeat3D.SlidingError
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
/-- A concrete choice of the two simultaneous scales in R6. -/
theorem slide_scales :
    Tendsto (fun n : ℕ => ((n+1).sqrt:ℝ)) atTop atTop ∧
    Tendsto (fun n : ℕ => ((n+1).sqrt:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => (n+1).sqrt) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k*k)] with n hn
    exact Nat.le_sqrt.mpr (by omega)
  have b : Tendsto (fun n : ℕ => ((n+1).sqrt:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp a
  refine ⟨b,squeeze_zero (fun _ => by positivity) ?_ ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop b)⟩
  intro n
  have p : 0<((n+1).sqrt:ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr (Nat.succ_pos n)
  rw [div_le_div_iff₀ (by positivity : 0<(n:ℝ)+1) p,one_mul]
  exact_mod_cast Nat.sqrt_le (n+1)

theorem slide_cost_limit (p k : ℤ) (c : ℂ) :
    Tendsto (fun n : ℕ => slideCost p k c (n+1).sqrt n) atTop (𝓝 0) := by
  have a := slide_scales.2.const_mul (2*π*|(p:ℝ)|)
  have b := (tendsto_const_nhds (x:=2*|(k:ℝ)|)).div_atTop slide_scales.1
  simpa only [slideCost,positionCost,Real.sqrt_zero,mul_zero,add_zero] using
    (a.const_mul ‖c‖).add (b.sqrt.const_mul ‖c‖)

end
end SlabHeat3D
