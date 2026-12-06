import SlabHeat3D.TrialKickTaylor
import Mathlib.MeasureTheory.SpecificCodomains.Pi

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M]

private theorem ray_bound {f : Phase n M → ℝ} (hf : HasTemperateGrowth f) (x v : Phase n M) (u : ℝ) (j : ℕ) :
    ‖iteratedDeriv j (fun r : ℝ => f (x+r • v)) u‖≤‖iteratedFDeriv ℝ j f (x+u • v)‖*‖v‖^j := by
  let A : ℝ →L[ℝ] Phase n M := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let F := fun y => f (x+y)
  have hF : ContDiff ℝ ∞ F := hf.1.comp (contDiff_const.add contDiff_id)
  change ‖iteratedDeriv j (F ∘ A) u‖≤_
  rw [iteratedDeriv_eq_iteratedFDeriv,A.iteratedFDeriv_comp_right hF _ (i:=j) (WithTop.coe_le_coe.mpr le_top),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have he : A 1=v := by simp [A]
  simp only [he,F,iteratedFDeriv_comp_add_left]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ j f (x+u • v)).le_opNorm (fun _ => v)

/-- Polynomial domination on the physical Gaussian product coupling. After
subtracting the linear kick, the compensated quotient has no small-time
singularity; the Gibbs state and normal sample enter in separate factors. -/
theorem physical_kick_polynomial_bound {f : Phase n M → ℝ} (hf : HasTemperateGrowth f) :
    ∃ k : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ (x v : Phase n M) (t : ℝ), t ∈ Ioc (0:ℝ) 1 →
      |(f (x+Real.sqrt t • v)-f x-Real.sqrt t*(fderiv ℝ f x v))/t| ≤
      C*(1+‖x‖)^k*(1+‖v‖)^(k+2) := by
  obtain ⟨k,C,hC,h⟩ := hf.norm_iteratedFDeriv_le_uniform 2
  refine ⟨k,C,hC,?_⟩
  intro x v t ht
  let F := fun u : ℝ => f (x+u • v)
  let a := Real.sqrt t
  have ha : 0<a := Real.sqrt_pos.mpr ht.1
  have ha1 : a≤1 := Real.sqrt_le_one.mpr ht.2
  have hf2 : ContDiff ℝ ∞ F := hf.1.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hb := taylor_mean_remainder_bound (n:=1) (C:=C*((1+‖x‖)*(1+‖v‖))^k*‖v‖^2)
    ha.le (hf2.of_le (show (↑(1+1:ℕ):WithTop ℕ∞)≤∞ by decide)).contDiffOn (right_mem_Icc.mpr ha.le)
  have hbd (y : ℝ) (hy : y ∈ Icc 0 a) : ‖iteratedDerivWithin (1+1) F (Icc 0 a) y‖≤
      C*((1+‖x‖)*(1+‖v‖))^k*‖v‖^2 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha) ((hf2.of_le (show (2:WithTop ℕ∞)≤∞ by decide)).contDiffAt) hy]
    apply (ray_bound hf x v y 2).trans; gcongr
    apply (h 2 le_rfl _).trans; gcongr
    have hyv : ‖y • v‖≤‖v‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hy.1]; exact mul_le_of_le_one_left (norm_nonneg _) (hy.2.trans ha1)
    nlinarith only [norm_add_le x (y • v),hyv,mul_nonneg (norm_nonneg x) (norm_nonneg v)]
  have hh := hb hbd
  have der : deriv F 0=fderiv ℝ f x v := by
    have h : HasDerivAt (fun u : ℝ => x+u • v) v 0 := by simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
    simpa [F] using ((hf.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h).deriv
  have he : taylorWithinEval F 1 (Icc 0 a) 0 a=f x+a*(fderiv ℝ f x v) := by
    rw [taylorWithinEval_succ,taylor_within_zero_eval]; simp only [Nat.zero_add]
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha)
      ((hf2.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).contDiffAt) (left_mem_Icc.mpr ha.le)]
    rw [iteratedDeriv_one,der]; simp [F,smul_eq_mul]
  rw [he,Real.norm_eq_abs,sub_zero] at hh
  simp only [Nat.factorial_one,Nat.cast_one,div_one,show (1+1:ℕ)=2 from rfl] at hh
  have hs : a^2=t := Real.sq_sqrt ht.1.le
  rw [hs] at hh
  rw [abs_div,abs_of_pos ht.1,div_le_iff₀ ht.1]
  rw [sub_sub]
  apply hh.trans; apply mul_le_mul_of_nonneg_right _ ht.1.le
  rw [mul_pow,pow_add]; have h2 : ‖v‖^2≤(1+‖v‖)^2 := by gcongr; linarith
  calc
    _ = C*(1+‖x‖)^k*(1+‖v‖)^k*‖v‖^2 := by ring
    _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity)

end
end SlabHeat3D
