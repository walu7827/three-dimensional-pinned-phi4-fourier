import SlabHeat3D.HeatStep

/-! Exact momentum variance in the original normalized Gibbs law, and the
untruncated initial power of the signed two-reservoir heat. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ProbabilityTheory BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

private def posFactor (ν g ε : ℝ) (q : Field n M) : ℝ :=
  Real.exp (-potential ν g ε q) * ∏ _i : Site n M, Real.sqrt (2*Real.pi)

private theorem split_weight (ν g ε : ℝ) (q p : Field n M) :
    weight ν g ε q p = posFactor ν g ε q * ∏ i, gaussianPDFReal 0 1 (p i) := by
  have c : Real.sqrt (2*Real.pi) ≠ 0 := by positivity
  unfold weight hamiltonian posFactor
  rw [neg_add,Real.exp_add,mul_comm (Real.exp _) (Real.exp _),mul_assoc,← Finset.prod_mul_distrib,
    ← Finset.sum_neg_distrib,Real.exp_sum]
  congr 1
  apply Finset.prod_congr rfl; intro i _
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,← mul_assoc,mul_inv_cancel₀ c,one_mul,neg_div]

private theorem momentum_test (i : Site n M) (f : ℝ → ℝ) :
    (∫ p : Field n M, (∏ j, gaussianPDFReal 0 1 (p j)) * f (p i)) = ∫ x, f x ∂gaussianReal 0 1 := by
  classical
  let G := fun (j : Site n M) (x : ℝ) => gaussianPDFReal 0 1 x * (if j=i then f x else 1)
  have he (p : Field n M) : (∏ j, G j (p j)) = (∏ j, gaussianPDFReal 0 1 (p j)) * f (p i) := by
    simp only [G,Finset.prod_mul_distrib]
    simp
  simp_rw [← he]
  rw [integral_fintype_prod_volume_eq_prod]
  have hj (j : Site n M) : (∫ x, G j x) = if j=i then (∫ x, f x ∂gaussianReal 0 1) else 1 := by
    by_cases h : j=i
    · simp [G,h,integral_gaussianReal_eq_integral_smul (v:=(1:ℝ≥0)) one_ne_zero,smul_eq_mul]
    · simp [G,h,integral_gaussianPDFReal_eq_one 0 (v:=(1:ℝ≥0)) one_ne_zero]
  simp_rw [hj]
  simp

theorem gibbs_momentum_test {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
    (i : Site n M) (f : ℝ → ℝ) : (∫ x, f (x.2 i) ∂gibbs n M ν g ε) = ∫ x, f x ∂gaussianReal 0 1 := by
  have hw (F : ℝ → ℝ) : (∫ x : Phase n M, weight ν g ε x.1 x.2 * F (x.2 i)) =
      (∫ q : Field n M, posFactor ν g ε q) * ∫ y, F y ∂gaussianReal 0 1 := by
    simp_rw [split_weight,mul_assoc]
    exact (integral_prod_mul (posFactor ν g ε)
      (fun p : Field n M => (∏ j, gaussianPDFReal 0 1 (p j)) * F (p i))).trans
      (congrArg _ (momentum_test i F))
  have hZ : partition n M ν g ε = ∫ q : Field n M, posFactor ν g ε q := by
    simpa [partition] using hw (fun _ => 1)
  rw [gibbs_integral_eq hν hg hε,hw,← hZ]
  field_simp [(partition_pos (n:=n) (M:=M) hν hg hε).ne']

theorem gibbs_momentum_law {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε) (i : Site n M) :
    HasLaw (fun x : Phase n M => x.2 i) (gaussianReal 0 1) (gibbs n M ν g ε) := by
  classical
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  let F := fun x : Phase n M => x.2 i
  have hm : Measurable F := (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm.aemeasurable,?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  have he := gibbs_momentum_test hν hg hε i (S.indicator (1 : ℝ → ℝ))
  have heq : (fun x : Phase n M => S.indicator (1 : ℝ → ℝ) (x.2 i)) = (F ⁻¹' S).indicator 1 := by
    funext x
    change S.indicator (1 : ℝ → ℝ) (F x) = (F ⁻¹' S).indicator (1 : Phase n M → ℝ) x
    by_cases hx : F x ∈ S
    · simp [Set.indicator,hx]
    · simp [Set.indicator,hx]
  rw [heq,integral_indicator_one (hm hS),integral_indicator_one hS] at he
  exact (ofReal_measureReal (μ:=gibbs n M ν g ε) (s:=F ⁻¹' S)).symm.trans
    ((congrArg ENNReal.ofReal he).trans (ofReal_measureReal (μ:=gaussianReal 0 1) (s:=S)))

theorem gibbs_momentum_unit {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε) (i : Site n M) :
    (∫ x, (x.2 i)^2 ∂gibbs n M ν g ε) = 1 := by
  rw [gibbs_momentum_test hν hg hε i (fun x => x^2)]
  have hv := variance_of_integral_eq_zero (μ:=gaussianReal 0 1) (X:=id) measurable_id.aemeasurable
    (integral_id_gaussianReal (μ:=0) (v:=1))
  exact hv.symm.trans variance_id_gaussianReal

theorem initial_face_moment {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε) (d : ℝ) (i : BathPort M) :
    (∫ z, (faceMomentum ν g ε d 0 i z)^2 ∂preparedLaw n M ν g ε) = 1 := by
  have h := (preparedState_initial_law (n:=n) (M:=M) hν hg hε d).integral_comp
    (f:=fun x : Phase n M => (x.2 (heatSite i))^2) (by fun_prop)
  exact h.trans (gibbs_momentum_unit hν hg hε (heatSite i))

variable {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε

omit [NeZero M] hν hg hε in
private theorem equilibrium_factor_sq (i : BathPort M) : (signedHeatFactor 0 i)^2 = 1/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rcases i with ⟨b,u⟩
  cases b <;> norm_num [signedHeatFactor,div_pow,h]

theorem initial_heatWeight_square (i : BathPort M) :
    (∫ z, (heatWeight ν g ε 0 0 i z)^2 ∂P) = 1/2 := by
  simp_rw [heatWeight,mul_pow]
  rw [integral_const_mul,initial_face_moment hν hg hε,equilibrium_factor_sq,mul_one]

private theorem initial_weight_meas (i : BathPort M) :
    Measurable[bathFiltration n M 0] (heatWeight ν g ε 0 0 i) :=
  measurable_const.mul ((measurable_pi_apply (heatSite i)).comp
    (measurable_snd.comp ((preparedState_progMeasurable hν hg hε 0).stronglyAdapted.adapted 0)))

theorem initial_heatWeight_L2 (i : BathPort M) : MemLp (heatWeight ν g ε 0 0 i) 2 P := by
  apply (memLp_two_iff_integrable_sq ((initial_weight_meas hν hg hε i).mono
    ((bathFiltration n M).le 0) le_rfl).aestronglyMeasurable).mpr
  apply Integrable.of_integral_ne_zero
  rw [initial_heatWeight_square hν hg hε i]
  norm_num

theorem initial_heat_power : (∫ z, ∑ i, (heatWeight ν g ε 0 0 i z)^2 ∂P) = area M := by
  rw [integral_finset_sum _ (fun i _ => (initial_heatWeight_L2 hν hg hε i).integrable_sq)]
  simp_rw [initial_heatWeight_square hν hg hε]
  simp [BathPort,area]
  ring

/-- Exact untruncated one-step normalization at preparation, with momenta held
at time zero throughout the step. -/
theorem initial_heat_step_variance (h : ℝ≥0) :
    (∫ z, (weightedBathStep 0 h (heatWeight ν g ε 0 0) z)^2 ∂P) = (h:ℝ)*area M := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  have he := weightedBathStep_condSquare hν hg hε 0 h (initial_weight_meas (n:=n) (M:=M) hν hg hε)
    (initial_heatWeight_L2 hν hg hε)
  change (∫ z, ((weightedBathStep 0 h (heatWeight ν g ε 0 0))^2) z ∂P) = _
  rw [← integral_condExp ((bathFiltration n M).le 0),integral_congr_ae he,integral_const_mul,
    initial_heat_power hν hg hε]

end
end SlabHeat3D
