import SlabHeat3D.Marks215Rise
import SlabHeat3D.Read193Delay
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

theorem q_step215 (l K i : ℕ) : q215 l K (i+1)≤q215 l K i := by
  have h : damping214 l K i≤damping214 l K (i+1) := by
    by_cases u : i≤K
    · rw [damping214,if_pos u]
      exact damping_pos215 _ _ _
    rw [damping214,damping214,if_neg u,if_neg (by omega)]
    apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
    · exact_mod_cast (show 2*(l+i)+4≤2*(l+(i+1))+4 by omega)
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤7/5) (by omega)) (by norm_num)
  have := damping_pos215 l K i
  unfold q215
  exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by linarith))

theorem quotient_zero215 (l K : ℕ) : product215 l K 0/q215 l K 0=1 := by
  simp [product215,q215,damping214]

theorem quotient_step215 (l K i : ℕ) :
    product215 l K (i+1)/q215 l K (i+1)=product215 l K i := by
  rw [product215,mul_div_cancel_right₀ _ (q_pos215 ..).ne']

theorem pay_q215 (l K i : ℕ) :
    q215 l K (i+1)*(product215 l K i/q215 l K i)≤product215 l K i := by
  rw [←mul_div_assoc,div_le_iff₀ (q_pos215 ..),mul_comm]
  exact mul_le_mul_of_nonneg_left (q_step215 ..) (product_pos215 ..).le

theorem delay_window215 {n : ℕ} (hn : 0<n) {B r h t : ℝ}
    (win : h≤(B-r)*n) (ht : t ∈ Icc (0:ℝ) ((n:ℝ)*r)) :
    t+h≤(B-(r-t/n))*n ∧ (n:ℝ)*r+h≤B*n ∧ t+h≤B*n := by
  have np : (n:ℝ)≠0 := by positivity
  rw [show B-(r-t/n)=B-r+t/n by ring,add_mul,div_mul_cancel₀ _ np]
  constructor
  · linarith
  · constructor <;> linarith [ht.2]

theorem clock_decay215 {n l K i : ℕ} {R h : ℝ} (hr : 0≤R) (hp : 0≤h) :
    (∫ t in Icc (0:ℝ) R,|Real.exp (-damping214 l K i*t/n)| *markDecay (t+h))≤
      13*delay193 h := by
  have c : Continuous (fun t : ℝ => |Real.exp (-damping214 l K i*t/n)|) := by fun_prop
  refine le_trans ?_ (delay193_integral hr hp)
  apply setIntegral_mono_on ((c.continuousOn.mul (delay193_cont hp)).integrableOn_compact isCompact_Icc)
    ((delay193_cont hp).integrableOn_compact isCompact_Icc) measurableSet_Icc
  intro t ht
  simp only [Pi.mul_apply]
  rw [abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (mark_decay_pos (add_nonneg ht.1 hp)).le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (damping_pos215 ..)) ht.1) (by positivity)))

theorem small_clock215 {n : ℕ} {ε b : ℝ} (scale : (n:ℝ)*ε^2≤b) :
    Real.sqrt n*ε≤Real.sqrt b := by
  apply le_trans (le_abs_self _)
  rw [←Real.sqrt_sq_eq_abs,mul_pow,Real.sq_sqrt (by positivity : 0≤(n:ℝ))]
  exact Real.sqrt_le_sqrt scale

end
end SlabHeat3D.EulerSum
