import SlabHeat3D.Read193FreshTime
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

/-- The time tail of d in R22 (193), divided by 13. -/
def delay193 (h : ℝ) := (1+h)^(-((1:ℝ)/13))

theorem delay193_pos {h : ℝ} (hp : 0≤h) : 0<delay193 h := by
  unfold delay193; positivity

theorem delay193_anti {h t : ℝ} (hp : 0≤h) (ht : h≤t) : delay193 t≤delay193 h :=
  Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)

theorem delay193_atTop : Tendsto delay193 atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/13)).comp
    (tendsto_atTop_mono (f:=id) (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id)

theorem delay193_on {h : ℝ} (hp : 0≤h) :
    ContinuousOn (fun t => delay193 (t+h)) (Icc (0:ℝ) R) := by
  apply (continuous_const.add (continuous_id.add continuous_const)).continuousOn.rpow continuousOn_const
  intro t ht
  exact Or.inl (show (1:ℝ)+(t+h)≠0 by linarith [ht.1])

theorem delay193_integral (hr : 0≤R) {h : ℝ} (hp : 0≤h) :
    (∫ t,markDecay (t+h) ∂μ)≤13*delay193 h := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_comp_add_right markDecay h]
  unfold markDecay
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x^(-((14:ℝ)/13))) 1]
  rw [integral_rpow (Or.inr ⟨by norm_num,by
    rw [uIcc_of_le (by linarith : 1+((0:ℝ)+h)≤1+(R+h))]
    intro u; linarith only [hp,u.1]⟩)]
  rw [show -((14:ℝ)/13)+1= -((1:ℝ)/13) by norm_num,zero_add]
  have u : 0≤(1+(R+h))^(-((1:ℝ)/13)) := by positivity
  unfold delay193
  linarith

/-- After rescaling the old-leg square average to the unit interval,
only its left endpoint fails to see a diverging delay. -/
def oldFactor193 (n : ℕ) :=
  Real.sqrt ((∫ t in Icc (0:ℝ) n,delay193 t^2)/(n:ℝ))

theorem oldFactor193_zero : Tendsto oldFactor193 atTop (𝓝 0) := by
  let f := fun (n : ℕ) (t : ℝ) => delay193 (n*t)^2
  let m := volume.restrict (Ioc (0:ℝ) 1)
  have h : Tendsto (fun n => ∫ t,f n t ∂m) atTop (𝓝 (∫ _t,(0:ℝ) ∂m)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1) _ (integrable_const _)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have z := delay193_anti (le_refl 0) (mul_nonneg (Nat.cast_nonneg n) ht.1.le)
      have v := delay193_pos (mul_nonneg (Nat.cast_nonneg n) ht.1.le)
      simpa [f,Real.norm_eq_abs,delay193] using pow_le_one₀ v.le
        (show delay193 (n*t)≤1 by simpa [delay193] using z) (n:=2)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simpa [f,Function.comp_def] using
        (delay193_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const ht.1)).pow 2
    · intro n
      have c : ContinuousOn (f n) (Ioc (0:ℝ) 1) := by
        unfold f delay193
        apply ContinuousOn.pow
        apply (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.rpow continuousOn_const
        intro t ht
        exact Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (Nat.cast_nonneg n) ht.1.le)))
      exact c.aestronglyMeasurable measurableSet_Ioc
  simp only [integral_zero] at h
  have z := h.sqrt
  rw [Real.sqrt_zero] at z
  refine z.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 0<(n:ℝ) := by positivity
  unfold oldFactor193 m f
  rw [←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun x => delay193 x^2) p.ne',
    mul_zero,mul_one,intervalIntegral.integral_of_le p.le,integral_Icc_eq_integral_Ioc,
    smul_eq_mul,div_eq_inv_mul]

end
end SlabHeat3D.EulerSum
