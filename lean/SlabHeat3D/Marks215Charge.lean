import SlabHeat3D.Marks215Clock
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

def markCost215 (ν C B b Z : ℝ) :=
  Z*(13*Real.sqrt b*freshCost ν 1 C+threeCost ν C*Real.sqrt (b*(B+1)))

theorem mark_cost_pos215 {ν C B b Z : ℝ} (hc : 0<C) (zp : 0≤Z) :
    0≤markCost215 ν C B b Z := by
  have : 0≤threeCost ν C := Real.sqrt_nonneg _
  unfold markCost215
  have f := fresh_cost_pos (ν:=ν) zero_le_one hc
  positivity

/-- The old case spends qᵢ₊₁ on the previous reading. Its input Y
is allowed to be larger than the full bound X by the factor 1/qᵢ. -/
theorem charge215 {n l K i : ℕ} {ν C B b Z ε r h X Y M : ℝ}
    (hn : 0<n) (a : 0≤ε) (scale : (n:ℝ)*ε^2≤b) (hr : r ∈ Icc (0:ℝ) B) (hp : 0≤h)
    (hc : 0<C) (zp : 0≤Z) (mp : 0≤M) (xp : 0≤X) (yp : 0≤Y)
    (pay : q215 l K (i+1)*Y≤X) :
    let w := fun t : ℝ => Real.exp (-damping214 l K (i+1)*t/n)
    let R := (n:ℝ)*r
    let H := Y*delay193 h/Real.sqrt n
    Real.sqrt n*ε*max
      ((∫ t in Icc (0:ℝ) R,|w t| *markDecay (t+h))*(M*Z*freshCost ν 1 C*X))
      (M*Z*threeCost ν C*Real.sqrt (∫ t in Icc (0:ℝ) R,(w t*H)^2))≤
        M*markCost215 ν C B b Z*X*delay193 h := by
  intro w R H
  have sn : 0<Real.sqrt n := by positivity
  have dp := delay193_pos hp
  have fp := fresh_cost_pos (ν:=ν) zero_le_one hc
  have tp : 0≤threeCost ν C := Real.sqrt_nonneg _
  have rp : 0≤R := mul_nonneg (by positivity) hr.1
  have hh : 0≤H := div_nonneg (mul_nonneg yp dp.le) sn.le
  unfold markCost215
  rw [mul_add Z,mul_add M,add_mul,add_mul,mul_max_of_nonneg _ _ (mul_nonneg sn.le a)]
  apply max_le
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have g : (∫ t in Icc (0:ℝ) R,|w t| *markDecay (t+h))≤13*delay193 h :=
      clock_decay215 rp hp
    refine (mul_le_mul (small_clock215 scale)
      (mul_le_mul_of_nonneg_right g (by positivity : 0≤M*Z*freshCost ν 1 C*X))
      (mul_nonneg (integral_nonneg_of_ae ?_) (by positivity)) (Real.sqrt_nonneg _)).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact mul_nonneg (abs_nonneg _) (mark_decay_pos (add_nonneg ht.1 hp)).le
    · ac_rfl
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have eq : Real.sqrt (∫ t in Icc (0:ℝ) R,(w t*H)^2)=
        Real.sqrt (∫ t in Icc (0:ℝ) R,w t^2)*H := by
      simp_rw [mul_pow,integral_mul_const,Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _),
        Real.sqrt_sq hh]
    rw [eq]
    have d : ε*Real.sqrt (∫ t in Icc (0:ℝ) R,w t^2)≤
        Real.sqrt (b*(B+1))*q215 l K (i+1) := damping_bound215 hn a scale hr
    have m : Real.sqrt n*H=Y*delay193 h := mul_div_cancel₀ _ sn.ne'
    calc
      _ = (M*Z*threeCost ν C)*(ε*Real.sqrt (∫ t in Icc (0:ℝ) R,w t^2))*(Real.sqrt n*H) := by ac_rfl
      _ ≤ (M*Z*threeCost ν C)*(Real.sqrt (b*(B+1))*q215 l K (i+1))*(Y*delay193 h) := by
        rw [m]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d (by positivity)) (by positivity)
      _ = M*(Z*(threeCost ν C*Real.sqrt (b*(B+1))))*(q215 l K (i+1)*Y)*delay193 h := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pay (by positivity)) dp.le

end
end SlabHeat3D.EulerSum
