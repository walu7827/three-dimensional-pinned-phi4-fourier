import SlabHeat3D.TerminalGaussian
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix

variable {M : ℕ} [NeZero M] {t : ℝ}

def terminalNoise (F : BathPort M → TerminalResponse t) (w : BathSample M) :=
  √2*∑ o,(F o).sample o w

theorem terminal_noise_block {ι : Type*} [Fintype ι] (ht : 0≤t)
    (F : ι → BathPort M → TerminalResponse t) :
    NormalBlock (bathLaw M) (fun i => terminalNoise (F i)) where
  meas := fun i => measurable_const.mul (Finset.measurable_fun_sum _ fun o _ => (F i o).sample_meas o)
  mem := fun i => (memLp_finset_sum univ fun o _ => (F i o).sample_mem o ht).const_mul _
  zero := fun i => by
    unfold terminalNoise
    rw [integral_const_mul,integral_finset_sum _ (fun o _ =>
      ((F i o).sample_mem o ht).integrable (by norm_num))]
    simp [TerminalResponse.sample_mean _ _ ht]
  gaussian := by
    intro c
    let X := fun (o : BathPort M) (w : BathSample M) => ∑ i,c i*(F i o).sample o w
    have g (o : BathPort M) : HasGaussianLaw (X o) (bathLaw M) :=
      TerminalResponse.sample_gaussian (fun i => F i o) o ht c
    have m (o : BathPort M) : Measurable (X o) :=
      Finset.measurable_fun_sum _ fun i _ => measurable_const.mul ((F i o).sample_meas o)
    have d : iIndepFun X (bathLaw M) := by
      let Y := fun (o : BathPort M) (v : ℝ≥0 → ℝ) => X o (fun _ => v)
      have a (o : BathPort M) : Measurable (Y o) :=
        (m o).comp (measurable_pi_lambda _ fun _ => measurable_id)
      exact iIndepFun_pi (μ:=fun _ : BathPort M => gaussianLimit) (fun o => (a o).aemeasurable)
    apply ((d.hasGaussianLaw_sum g).smul (Real.sqrt 2)).congr
    refine ae_of_all _ fun w => ?_
    simp only [Pi.smul_apply,smul_eq_mul,sum_apply,X,terminalNoise]
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun i _ => by rw [←mul_sum,mul_left_comm]

theorem terminal_noise_pair (ht : 0≤t) (F G : BathPort M → TerminalResponse t) :
    (∫ w,terminalNoise F w*terminalNoise G w ∂bathLaw M)=
      2*∫ r in (0:ℝ)..t,∑ o,(F o).q r*(G o).q r := by
  have k (o p : BathPort M) : Integrable (fun w => (F o).sample o w*(G p).sample p w) (bathLaw M) := ((F o).sample_mem o ht).integrable_mul ((G p).sample_mem p ht)
  have d (o : BathPort M) : IntervalIntegrable (fun r => (F o).q r*(G o).q r) volume 0 t := ((F o).continuous_q.mul (G o).continuous_q).intervalIntegrable
    (μ:=volume) 0 t
  have e (x y : ℝ) : √2*x*(√2*y)=2*(x*y) := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)]
  unfold terminalNoise
  simp_rw [e,integral_const_mul]
  congr 1
  simp_rw [sum_mul,mul_sum]
  rw [integral_finset_sum _ (fun o _ => integrable_finset_sum _ (fun p _ => k o p)),
    intervalIntegral.integral_finset_sum (fun o _ => d o)]
  apply sum_congr rfl
  intro o _
  rw [integral_finset_sum _ (fun p _ => k o p)]
  simp_rw [TerminalResponse.sample_pair _ _ _ _ ht]
  simp

end
end SlabHeat3D
