import SlabHeat3D.SymmetricHeat

/-! The fixed-time Brownian correction between the symmetric and the
left-endpoint heat readings in response.tex 28–34. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ProbabilityTheory BigOperators Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
variable (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
local notation "P" => preparedLaw n M ν g ε
include hν hg hε

/-- Fourth moment on an original prepared Brownian port, including zero duration. -/
theorem bathIncrement_fourth_moment (i : BathPort M) (s h : ℝ≥0) :
    (∫ z, (bathIncrement i s h z)^4 ∂P) = 3*(h:ℝ)^2 := by
  have hl := (bathIncrement_law (n:=n) hν hg hε i s h).integral_comp
    (f:=fun x : ℝ => x^4) (by fun_prop)
  have hv := centralMoment_two_mul_gaussianReal 0 (NNReal.sqrt h) 2
  rw [NNReal.sq_sqrt] at hv
  norm_num [centralMoment,integral_id_gaussianReal,Nat.doubleFactorial] at hv
  change (∫ z, (bathIncrement i s h z)^4 ∂P) = _ at hl
  rw [hl,hv]
  rw [show Real.sqrt (h:ℝ)^4 = (Real.sqrt (h:ℝ)^2)^2 by ring,Real.sq_sqrt h.coe_nonneg]
  ring

/-- The squared Brownian increment has a finite second moment. -/
theorem bathIncrement_sq_memLp (i : BathPort M) (s h : ℝ≥0) :
    MemLp (fun z => (bathIncrement i s h z)^2) 2 P := by
  by_cases hh : h=0
  · subst h; simp [bathIncrement]
  apply (memLp_two_iff_integrable_sq ((bathIncrement_measurable i s h).pow_const 2).aestronglyMeasurable).mpr
  apply Integrable.of_integral_ne_zero
  simp_rw [← pow_mul]
  rw [show 2*2=4 by decide,bathIncrement_fourth_moment hν hg hε]
  positivity

def bathSquares (i : BathPort M) (h : ℝ≥0) (N : ℕ) (z : PreparedSample n M) : ℝ :=
  ∑ k ∈ Finset.range N, bathIncrement i ((k:ℝ≥0)*h) h z ^ 2

theorem bathSquares_mse (i : BathPort M) (h : ℝ≥0) (N : ℕ) :
    (∫ z, (bathSquares i h N z - N*(h:ℝ))^2 ∂P) = 2*N*(h:ℝ)^2 := by
  classical
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  let t := fun k : ℕ => (k:ℝ≥0)*h
  let X := fun k z => (bathIncrement (n:=n) i (t k) h z)^2
  have hs (k) : t k+h = t (k+1) := by simp [t,add_mul]
  have hL (k) : MemLp (X k) 2 P := bathIncrement_sq_memLp hν hg hε i (t k) h
  have he (k) : (∫ z, X k z ∂P) = (h:ℝ) := by
    simpa only [X,sq,if_pos rfl] using increment_cross_moment (n:=n) hν hg hε (t k) h i i
  have hv (k) : variance (X k) P = 2*(h:ℝ)^2 := by
    rw [variance_eq_sub (hL k),he]
    change (∫ z, ((bathIncrement i (t k) h z)^2)^2 ∂P) - _ = _
    simp_rw [← pow_mul]
    rw [show 2*2=4 by decide,bathIncrement_fourth_moment hν hg hε]; ring
  have hp (k l : ℕ) (hkl : k<l) : IndepFun (X k) (X l) P := by
    have hm := (portBrownian_filtered (n:=n) hν hg hε i).stronglyAdapted.adapted
    have hmono : Monotone t := fun a b hab => mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (zero_le _)
    have hA : Measurable[bathFiltration n M (t l)] (X k) := by
      unfold X bathIncrement; rw [hs]
      exact (((hm _).mono ((bathFiltration n M).mono (hmono hkl)) le_rfl).sub
        ((hm _).mono ((bathFiltration n M).mono (hmono hkl.le)) le_rfl)).pow_const 2
    have hF : Measurable (fun x : BathSample M => x i h ^ 2) :=
      ((measurable_pi_apply h).comp (measurable_pi_apply i)).pow_const 2
    exact future_indep_past hν hg hε (t l) hF hA
  have hp' : Set.Pairwise (↑(Finset.range N)) (fun k l => IndepFun (X k) (X l) P) := by
    intro k _ l _ hkl; rcases lt_or_gt_of_ne hkl with h|h
    · exact hp k l h
    · exact (hp l k h).symm
  let S := ∑ k ∈ Finset.range N, X k
  have hS : MemLp S 2 P := memLp_finset_sum' _ (fun k _ => hL k)
  have hfun (z) : S z = bathSquares i h N z := by simp [S,X,t,bathSquares,Finset.sum_apply]
  have hE : (∫ z, S z ∂P) = N*(h:ℝ) := by
    simp only [S,Finset.sum_apply]
    rw [integral_finset_sum _ (fun k _ => (hL k).integrable (by norm_num))]
    simp only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hV := IndepFun.variance_sum (fun k (_ : k ∈ Finset.range N) => hL k) hp'
  change variance S P = _ at hV
  rw [variance_eq_integral hS.aemeasurable,hE] at hV
  simp_rw [hfun,hv] at hV
  rw [hV]; simp [nsmul_eq_mul]; ring

def portQuadraticSum (i : BathPort M) (T : ℝ≥0) (N : ℕ) := bathSquares (n:=n) i (T/N) N

theorem portQuadraticSum_mse (i : BathPort M) (T : ℝ≥0) {N : ℕ} (hN : 0 < N) :
    (∫ z, (portQuadraticSum i T N z - (T:ℝ))^2 ∂P) = 2*(T:ℝ)^2/N := by
  have h := bathSquares_mse (n:=n) hν hg hε i (T/N) N
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [NNReal.coe_div,NNReal.coe_natCast,show (N:ℝ)*((T:ℝ)/N) = T by field_simp] at h
  exact h.trans (by field_simp)

theorem portQuadraticSum_dyadic_ae (i : BathPort M) (T : ℝ≥0) :
    ∀ᵐ z ∂P, Tendsto (fun k : ℕ => portQuadraticSum i T (2^k) z) atTop (𝓝 (T:ℝ)) := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  let D := fun (k : ℕ) z => (portQuadraticSum (n:=n) i T (2^k) z - (T:ℝ))^2
  have hm (k) : Measurable (D k) := by
    have hm' : Measurable (portQuadraticSum (n:=n) i T (2^k)) := by
      unfold portQuadraticSum bathSquares
      exact Finset.measurable_sum _ (fun j _ => (bathIncrement_measurable _ _ _).pow_const 2)
    exact (hm'.sub measurable_const).pow_const 2
  have hi (k) : Integrable (D k) P := by
    have hL : MemLp (portQuadraticSum i T (2^k)) 2 P := by
      unfold portQuadraticSum bathSquares
      exact memLp_finset_sum _ (fun j _ => bathIncrement_sq_memLp hν hg hε i _ _)
    exact (hL.sub (memLp_const (T:ℝ))).integrable_sq
  let G := fun k z => ENNReal.ofReal (D k z)
  have he (k) : (∫⁻ z, G k z ∂P) = ENNReal.ofReal (2*(T:ℝ)^2 / 2^k) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi k) (ae_of_all _ (fun _ => sq_nonneg _))]
    simpa only [D,Nat.cast_pow,Nat.cast_ofNat] using congrArg ENNReal.ofReal
      (portQuadraticSum_mse (n:=n) hν hg hε i T (N:=2^k) (by positivity))
  have hs : Summable (fun k : ℕ => 2*(T:ℝ)^2 / 2^k) := by
    simpa only [one_div,div_eq_mul_inv,one_mul,inv_pow] using summable_geometric_two.mul_left (2*(T:ℝ)^2)
  have hfin : (∫⁻ z, ∑' k, G k z ∂P) ≠ ⊤ := by
    rw [lintegral_tsum (fun k => (hm k).ennreal_ofReal.aemeasurable)]
    change (∑' k, ∫⁻ z, G k z ∂P) ≠ ⊤
    simp_rw [he]; exact hs.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum (fun k => (hm k).ennreal_ofReal.aemeasurable)) hfin] with z hz
  have ht := (ENNReal.summable_toReal hz.ne).tendsto_atTop_zero
  have ht' : Tendsto (fun k => D k z) atTop (𝓝 0) := by
    have hn (k) : 0 ≤ D k z := sq_nonneg _
    simpa only [G,ENNReal.toReal_ofReal (hn _)] using ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [D,Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.dist_eq,Function.comp_def] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp ht')

end
end SlabHeat3D
