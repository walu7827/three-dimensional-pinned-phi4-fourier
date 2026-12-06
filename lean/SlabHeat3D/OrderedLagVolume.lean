import SlabHeat3D.WindowShift
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

/-- Integrate out the first lag in the ordered simplex of (118). -/
theorem ordered_lag_integral {r : ℝ} (hr : 0≤r) (M F : ℝ) (j : ℕ) :
    (∫ w in Ioc 0 r, ((r-w)*M)^j / (j.factorial:ℝ) * (M*F)) =
      (r*M)^(j+1) / ((j+1).factorial:ℝ) * F := by
  simp_rw [mul_pow,div_eq_mul_inv,integral_mul_const]
  rw [←intervalIntegral.integral_of_le hr,intervalIntegral.integral_comp_sub_left
    (fun x : ℝ => x^j),sub_self,sub_zero,integral_pow,zero_pow (Nat.succ_ne_zero j),
    sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ M,mul_inv]
  ring

end
end SlabHeat3D
