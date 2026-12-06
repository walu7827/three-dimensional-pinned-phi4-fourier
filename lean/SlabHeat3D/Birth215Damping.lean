import SlabHeat3D.Birth215Rise
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

/-- R24 §4, including the undamped initial segment. -/
def q215 (l K i : ℕ) : ℝ := (Real.sqrt (1+damping214 l K i))⁻¹

def product215 (l K : ℕ) : ℕ → ℝ
  | 0 => 1
  | i+1 => product215 l K i*q215 l K (i+1)

theorem damping_pos215 (l K i : ℕ) : 0≤damping214 l K i := by
  unfold damping214; split <;> positivity

theorem q_pos215 (l K i : ℕ) : 0<q215 l K i := by
  have := damping_pos215 l K i
  unfold q215; positivity

theorem product_pos215 (l K i : ℕ) : 0<product215 l K i := by
  induction i with
  | zero => exact zero_lt_one
  | succ i ih => exact mul_pos ih (q_pos215 _ _ _)

private theorem damping_integral215 {N r s : ℝ} (hn : 0<N) (hr : 0≤r) (hs : 0≤s) :
    (1+s)*(∫ t in Icc (0:ℝ) (N*r),Real.exp (-s*t/N)^2)≤N*(r+1) := by
  let w := fun t => Real.exp (-s*t/N)^2
  have c : Continuous w := by unfold w; fun_prop
  have h : (∫ t in Icc (0:ℝ) (N*r),w t)≤N*r := by
    have m : (∫ _ in Icc (0:ℝ) (N*r),(1:ℝ))=N*r := by
      rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left (mul_nonneg hn.le hr),
        smul_eq_mul,mul_one]
    refine le_trans ?_ m.le
    apply setIntegral_mono_on (c.continuousOn.integrableOn_compact isCompact_Icc)
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
    intro t ht
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) ht.1) hn.le))
  have d : s*(∫ t in Icc (0:ℝ) (N*r),w t)≤N := by
    rcases hs.eq_or_lt with e|e
    · rw [←e,zero_mul]; exact hn.le
    have neg : -2*s/N<0 := by apply div_neg_of_neg_of_pos _ hn; nlinarith
    have eq : w=fun t => Real.exp ((-2*s/N)*t) := by
      funext t
      unfold w
      rw [sq,←Real.exp_add]
      congr 1; ring
    rw [eq,integral_Icc_eq_integral_Ioc]
    refine (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (integrableOn_exp_mul_Ioi neg 0)
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Eventually.of_forall fun _ h => h.1)) hs).trans ?_
    rw [integral_exp_mul_Ioi neg,mul_zero,Real.exp_zero]
    field_simp
    linarith
  change (1+s)*(∫ t in Icc (0:ℝ) (N*r),w t)≤_
  linarith

theorem damping_bound215 {n l K i : ℕ} (hn : 0<n) {ε B b r : ℝ} (a : 0≤ε)
    (scale : (n:ℝ)*ε^2≤b) (hr : r ∈ Icc (0:ℝ) B) :
    ε*Real.sqrt (∫ t in Icc (0:ℝ) ((n:ℝ)*r),Real.exp (-damping214 l K i*t/n)^2)≤
      Real.sqrt (b*(B+1))*q215 l K i := by
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have sp := damping_pos215 l K i
  have bp := (mul_nonneg np.le (sq_nonneg ε)).trans scale
  have rp := hr.1.trans hr.2
  rw [q215,←div_eq_mul_inv,le_div_iff₀ (by positivity : 0<Real.sqrt (1+damping214 l K i))]
  rw [←Real.sqrt_sq a,←Real.sqrt_mul (sq_nonneg _),
    ←Real.sqrt_mul (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))]
  apply Real.sqrt_le_sqrt
  rw [mul_assoc,mul_comm _ (1+damping214 l K i)]
  have h := damping_integral215 np hr.1 sp
  calc
    _ ≤ ε^2*((n:ℝ)*(r+1)) := by
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = (n:ℝ)*ε^2*(r+1) := by ring
    _ ≤ _ := mul_le_mul scale (by linarith [hr.2]) (by linarith [hr.1]) bp

end
end SlabHeat3D.EulerSum
