import SlabHeat3D.ClockFixedWindow
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- The exact R5 (42) error budget, before either limit. -/
def clockWindowError (C U : ℝ) (ε : ℕ → ℝ) (n : ℕ) :=
  C*(1/(n:ℝ)+(U^(-(1/6):ℝ)+(U+U^2)*(ε n+Real.sqrt (1/((n:ℝ)+1)))+
    U/n*Real.log (2+n)))

/-- With U fixed, all terms but C U^(-1/6) vanish. In particular the
logarithmic loss uses log(2+n)/n at the actual board size. -/
theorem clock_window_error_limit {ε : ℕ → ℝ} (t : Tendsto ε atTop (𝓝 0)) (C U : ℝ) :
    Tendsto (clockWindowError C U ε) atTop (𝓝 (C*U^(-(1/6):ℝ))) := by
  have a := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
    ((tendsto_const_nhds (x := (2:ℝ))).add_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have b : Tendsto (fun n : ℕ => U/n*Real.log (2+n)) atTop (𝓝 0) := by
    have v := a.const_mul U
    rw [mul_zero] at v
    exact v.congr fun n => by simp; ring
  have d := (t.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt).const_mul (U+U^2)
  have r := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add
    (((tendsto_const_nhds (x := U^(-(1/6):ℝ))).add d).add b)).const_mul C
  simpa only [Real.sqrt_zero,add_zero,mul_zero,zero_add] using r

theorem clock_window_error_removed (C : ℝ) :
    Tendsto (fun j : ℕ => C*(j:ℝ)^(-(1/6):ℝ)) atTop (𝓝 0) := by
  simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C

end
end SlabHeat3D
