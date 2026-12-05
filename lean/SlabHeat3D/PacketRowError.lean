import SlabHeat3D.PhysicalForcingLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- Pointwise scale from (47) after taking the multiplier at the carrier.
Its square summed over all n+1 rows is O(1/w). -/
def packetRowScale (n : ℕ) := ((n:ℝ)/packetWidth n^2)/Real.sqrt (packetWidth n)

theorem packet_row_nonneg (n : ℕ) : 0≤packetRowScale n := by
  unfold packetRowScale
  positivity

theorem width_le_layers (hn : 0<n) : packetWidth n≤n := by
  have a : (1:ℝ)≤n := by exact_mod_cast hn
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le a (by norm_num : (3:ℝ)/4≤1)

theorem row_scale_limit {q : ∀ n,Fin (n+1) → ℂ} {C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop,∀ r,‖q n r‖≤C*packetRowScale n) :
    Tendsto (fun n => cLength (q n)) atTop (𝓝 0) := by
  have z := (tendsto_const_nhds (x:=2*C^2)).div_atTop packet_width_top
  have a : Tendsto (fun n => cMass (q n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => c_mass_nonneg _) ?_ z
    filter_upwards [h,eventually_gt_atTop 0] with n e hn
    have w := packet_width_pos hn
    have b : packetWidth n^4=(n:ℝ)^3 := by
      rw [packetWidth,←Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      norm_num
    have u : (n:ℝ)+1≤2*n := by
      have v : (1:ℝ)≤n := by exact_mod_cast hn
      linarith
    calc
      _ ≤ ∑ _r : Fin (n+1),(C*packetRowScale n)^2 :=
        sum_le_sum fun r _ => pow_le_pow_left₀ (norm_nonneg _) (e r) _
      _ ≤ 2*n*(C*packetRowScale n)^2 := by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        exact mul_le_mul_of_nonneg_right u (sq_nonneg _)
      _ = _ := by
        rw [packetRowScale,mul_pow,div_pow,div_pow,Real.sq_sqrt w.le,
          show (packetWidth n^2)^2=(n:ℝ)^3 by rw [←b]; ring]
        field_simp
  simpa only [cLength,Real.sqrt_zero] using a.sqrt

theorem flight_lift_length (p : Face M) (q : N → ℂ) :
    cLength (flightLift p q)=cLength q := by
  unfold cLength cMass
  rw [Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro r _
  exact (c_length_sq (fun x => q r*transverseWave p x)).symm.trans
    (congrArg (fun y : ℝ => y^2) (transverse_row_length p (q r)))

theorem lifted_difference (p : Face M) (q v : N → ℂ) :
    cLength (flightLift p q-flightLift p v)=cLength (q-v) := by
  rw [←flight_lift_length p (q-v)]
  congr 1
  funext i
  simp [flightLift,sub_mul]

end
end SlabHeat3D
