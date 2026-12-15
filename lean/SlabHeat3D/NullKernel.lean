import SlabHeat3D.NullLocal
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # M3, pr:gap null space: smooth integrals of one copy of a function

Paper (proof of Proposition pr:gap): "Each term on the right is a smooth
integral of one copy of `f^♯`." For a compactly supported `C¹` kernel and a
locally integrable function, the partial integral is differentiable in the
free variable, and Fubini splits the full integral.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter
noncomputable section
open scoped Topology

variable {X Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q]
  {μ : Measure Q} [IsFiniteMeasureOnCompacts μ]
  {G : X × Q → ℝ} {g : Q → ℝ}

/-- The partial integral of the kernel against one copy of `g`. -/
def kernelInt (μ : Measure Q) (G : X × Q → ℝ) (g : Q → ℝ) (x : X) : ℝ := ∫ q,G (x,q)*g q ∂μ

private theorem bound_exists (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) :
    ∃ C,0 ≤ C ∧ ∀ z,|G z| ≤ C ∧ ‖fderiv ℝ G z‖ ≤ C := by
  obtain ⟨A,hA⟩ := hG.continuous.bounded_above_of_compact_support hc
  obtain ⟨B,hB⟩ := (hG.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hc.fderiv (𝕜:=ℝ))
  refine ⟨max (max A B) 0,le_max_right _ _,fun z => ⟨?_,?_⟩⟩
  · exact (Real.norm_eq_abs _ ▸ hA z).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hB z).trans ((le_max_right _ _).trans (le_max_left _ _))

private theorem zero_off (hc : HasCompactSupport G) {x : X} {q : Q}
    (h : q ∉ Prod.snd '' tsupport G) : G (x,q)=0 ∧ fderiv ℝ G (x,q)=0 := by
  have n : (x,q) ∉ tsupport G := fun m => h ⟨_,m,rfl⟩
  exact ⟨image_eq_zero_of_notMem_tsupport n,
    Function.notMem_support.1 fun m => n (support_fderiv_subset ℝ m)⟩

private theorem snd_compact (hc : HasCompactSupport G) : IsCompact (Prod.snd '' tsupport G) :=
  hc.isCompact.image continuous_snd

/-- The common dominating function. -/
private theorem dominate (hc : HasCompactSupport G) (hg : LocallyIntegrable g μ) (C : ℝ) :
    Integrable (fun q => C*‖(Prod.snd '' tsupport G).indicator g q‖) μ := by
  have k := snd_compact hc
  exact (((hg.integrableOn_isCompact k).integrable_indicator k.isClosed.measurableSet).norm).const_mul C

theorem kernel_integrable (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G)
    (hg : LocallyIntegrable g μ) (x : X) : Integrable (fun q => G (x,q)*g q) μ := by
  obtain ⟨C,C0,hC⟩ := bound_exists hG hc
  refine (dominate hc hg C).mono' ?_ (Eventually.of_forall fun q => ?_)
  · exact ((hG.continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable).mul
      hg.aestronglyMeasurable
  · by_cases h : q ∈ Prod.snd '' tsupport G
    · rw [indicator_of_mem h,norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC _).1 (norm_nonneg _)
    · rw [(zero_off hc h).1,zero_mul,norm_zero]
      positivity

/-- **The partial integral is differentiable.** -/
theorem kernel_hasFDerivAt (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G)
    (hg : LocallyIntegrable g μ) (x₀ : X) :
    HasFDerivAt (kernelInt μ G g)
      (∫ q,g q • (fderiv ℝ G (x₀,q)).comp (ContinuousLinearMap.inl ℝ X Q) ∂μ) x₀ := by
  obtain ⟨C,C0,hC⟩ := bound_exists hG hc
  have d (x : X) (q : Q) : HasFDerivAt (fun x => G (x,q)*g q)
      (g q • (fderiv ℝ G (x,q)).comp (ContinuousLinearMap.inl ℝ X Q)) x := by
    have a := ((hG.differentiable one_ne_zero) (x,q)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x q)
    exact a.mul_const (g q)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound:=fun q =>
    C*‖(Prod.snd '' tsupport G).indicator g q‖) univ_mem
    (Eventually.of_forall fun x => (kernel_integrable hG hc hg x).aestronglyMeasurable)
    (kernel_integrable hG hc hg x₀) ?_ (Eventually.of_forall fun q x _ => ?_) (dominate hc hg C)
    (Eventually.of_forall fun q x _ => d x q)
  · exact hg.aestronglyMeasurable.smul
      ((((hG.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_right x₀)).clm_comp
        continuous_const).aestronglyMeasurable)
  · by_cases h : q ∈ Prod.snd '' tsupport G
    · dsimp only
      rw [indicator_of_mem h,norm_smul,mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ X Q)
        (norm_nonneg _)).trans ?_
      rw [mul_one]
      exact (hC _).2
    · rw [(zero_off hc h).2,ContinuousLinearMap.zero_comp,smul_zero,norm_zero]
      positivity

theorem kernel_differentiable (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G)
    (hg : LocallyIntegrable g μ) : Differentiable ℝ (kernelInt μ G g) :=
  fun x => (kernel_hasFDerivAt hG hc hg x).differentiableAt

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {ν : Measure X} [IsFiniteMeasureOnCompacts ν] [SFinite μ] [SFinite ν]

/-- **Fubini for the kernel against a locally integrable weight in the free variable.** -/
theorem kernel_fubini (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G)
    (hg : LocallyIntegrable g μ) {φ : X → ℝ} (hφ : LocallyIntegrable φ ν) :
    Integrable (fun p : X × Q => φ p.1*(G p*g p.2)) (ν.prod μ) ∧
    ∫ p : X × Q,φ p.1*(G p*g p.2) ∂(ν.prod μ)=∫ x,φ x*kernelInt μ G g x ∂ν := by
  obtain ⟨C,C0,hC⟩ := bound_exists hG hc
  have kx : IsCompact (Prod.fst '' tsupport G) := hc.isCompact.image continuous_fst
  have ix : Integrable ((Prod.fst '' tsupport G).indicator (fun x => C*‖φ x‖)) ν :=
    IntegrableOn.integrable_indicator ((hφ.integrableOn_isCompact kx).norm.const_mul C)
      kx.isClosed.measurableSet
  have iq := dominate hc hg 1
  have i : Integrable (fun p : X × Q => φ p.1*(G p*g p.2)) (ν.prod μ) := by
    refine (ix.mul_prod iq).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact hφ.aestronglyMeasurable.comp_fst.mul
        (hG.continuous.aestronglyMeasurable.mul (hg.aestronglyMeasurable.comp_snd))
    · by_cases h : p ∈ tsupport G
      · have h1 : p.1 ∈ Prod.fst '' tsupport G := ⟨p,h,rfl⟩
        have h2 : p.2 ∈ Prod.snd '' tsupport G := ⟨p,h,rfl⟩
        rw [indicator_of_mem h1,indicator_of_mem h2,norm_mul,norm_mul,one_mul,Real.norm_eq_abs]
        have b := (hC p).1
        have c := norm_nonneg (g p.2)
        have a := norm_nonneg (φ p.1)
        calc ‖φ p.1‖ * (|G p| * ‖g p.2‖) ≤ ‖φ p.1‖ * (C * ‖g p.2‖) := by gcongr
          _=C*‖φ p.1‖*‖g p.2‖ := by ring
      · rw [image_eq_zero_of_notMem_tsupport h,zero_mul,mul_zero,norm_zero]
        exact mul_nonneg (by
          by_cases h1 : p.1 ∈ Prod.fst '' tsupport G
          · rw [indicator_of_mem h1]; positivity
          · rw [indicator_of_notMem h1]) (by positivity)
  refine ⟨i,?_⟩
  rw [integral_prod _ i]
  congr 1
  funext x
  rw [kernelInt,←integral_const_mul]

theorem kernel_weighted_integrable (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G)
    (hg : LocallyIntegrable g μ) {φ : X → ℝ} (hφ : LocallyIntegrable φ ν) :
    Integrable (fun x => φ x*kernelInt μ G g x) ν := by
  have i := (kernel_fubini (μ:=μ) hG hc hg hφ).1.integral_prod_left
  refine i.congr (Eventually.of_forall fun x => ?_)
  simp only [kernelInt]
  rw [integral_const_mul]

end
end SlabHeat3D
