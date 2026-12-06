import SlabHeat3D.MovingDerivatives
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Complex.I

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → ℂ} {s : Set E} {t : Set ℝ}
    (hs : IsCompact s) (ht : IsCompact t)
    (h : ∀ p ∈ s,∀ u,ContDiffAt ℝ ∞ (Function.uncurry f) (p,u))
    (hz : ∀ p ∈ s,tsupport (f p) ⊆ t)

include h in
private theorem slice_smooth {p : E} (hp : p ∈ s) : ContDiff ℝ ∞ (f p) :=
  contDiff_iff_contDiffAt.mpr fun u =>
    (h p hp u).comp (f:=fun v => (p,v)) u (contDiffAt_const.prodMk contDiffAt_id)

include ht hz h in
private theorem slice_integrable {p : E} (hp : p ∈ s) (m : ℕ) :
    Integrable (iteratedDeriv m (f p)) := by
  have c : Continuous (iteratedDeriv m (f p)) :=
    continuous_iff_continuousAt.mpr fun u => ((frequency_derivative_smooth (h p hp u) m).continuousAt.comp
      (f:=fun v => (p,v)) (continuousAt_const.prodMk continuousAt_id))
  exact c.integrable_of_hasCompactSupport (ht.of_isClosed_subset (isClosed_tsupport _)
    ((frequency_derivative_support _ _).trans (hz p hp)))

include hs ht h hz in
private theorem slice_transform_bound (m : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ p ∈ s,∀ x : ℝ,‖𝓕 (iteratedDeriv m (f p)) x‖≤C := by
  obtain ⟨B,hB,b⟩ := frequency_derivative_bound hs ht (fun p hp u _ => h p hp u) m
  refine ⟨B*volume.real t,mul_nonneg hB measureReal_nonneg,fun p hp x => ?_⟩
  rw [Real.fourier_eq,←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=t)]
  · exact norm_setIntegral_le_of_norm_le_const ht.measure_lt_top
      (fun u hu => by rw [Circle.norm_smul]; exact b p hp u hu)
  · intro u hu
    have a : iteratedDeriv m (f p) u=0 := by
      by_contra e
      exact hu (hz p hp (frequency_derivative_support _ m (subset_tsupport _ e)))
    rw [a,smul_zero]

include hs ht h hz in
/-- Integration by parts in the scaled frequency for (47). Both the
undifferentiated transform and its weighted bound are uniform in p. -/
theorem compact_fourier_decay (m : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ p ∈ s,∀ x : ℝ,(1+|x|)^m*‖𝓕 (f p) x‖≤C := by
  obtain ⟨A,ha,a⟩ := slice_transform_bound hs ht h hz 0
  obtain ⟨B,hb,b⟩ := slice_transform_bound hs ht h hz m
  refine ⟨2^m*(A+B),by positivity,fun p hp x => ?_⟩
  rcases le_total |x| 1 with hx|hx
  · have z := a p hp x
    rw [iteratedDeriv_zero] at z
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1+|x|≤2) _)
      (z.trans (le_add_of_nonneg_right hb)) (norm_nonneg _) (by positivity)
  · have z := b p hp x
    rw [Real.fourier_iteratedDeriv (N:=⊤) (slice_smooth h hp)
      (fun j _ => slice_integrable ht h hz hp j) le_top] at z
    simp only [smul_eq_mul,norm_mul,norm_pow,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos] at z
    norm_num at z
    have e : 1+|x|≤2*π*|x| := by nlinarith [Real.two_le_pi]
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e m) (norm_nonneg _))
    exact z.trans ((le_add_of_nonneg_left ha).trans (le_mul_of_one_le_left
      (add_nonneg ha hb) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))))

end
end SlabHeat3D
