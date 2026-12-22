import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# M4: Schur's test in time (le:gr-read (i))

growing.tex, proof of le:gr-read (i):
> the two-time kernel of the reading is the entrywise product of three such
> matrices, whose absolute row and column sums are at most `Cϱ(|t-u|)` (one
> maximal entry, two square sums). Schur's test in time and projection to
> the initial state give (i).

Abstract form (`time_schur`): if the two-time kernel `T(u)T(t)^*` has norm at
most `κ(t,u)` with row and column integrals at most `M`, then
`∫_0^N‖T(t)f‖²dt≤M‖f‖²`. The proof is the `TT^*` argument: with
`w=∫T(t)^*T(t)f`, `⟨f,w⟩=∫‖Tf‖²` and `‖w‖²≤M∫‖Tf‖²`.
-/

namespace SlabHeat3D.FiniteMin
open MeasureTheory intervalIntegral Set ContinuousLinearMap

theorem interval_swap {N : ℝ} (hN : 0 ≤ N) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    ∫ u in (0)..N,∫ t in (0)..N,f t u=∫ t in (0)..N,∫ u in (0)..N,f t u := by
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc 0 N)).prod (volume.restrict (Ioc 0 N))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le hN]
  exact (integral_integral_swap hi).symm

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- **Schur's test in time.** -/
theorem time_schur (T : ℝ → H →L[ℝ] K) (hT : Continuous T) (κ : ℝ → ℝ → ℝ)
    (hκ : Continuous (Function.uncurry κ)) (hκ0 : ∀ t u,0 ≤ κ t u) {N M : ℝ} (hN : 0 ≤ N)
    (hTT : ∀ t ∈ Icc 0 N,∀ u ∈ Icc 0 N,‖(T u).comp (adjoint (T t))‖ ≤ κ t u)
    (hrow : ∀ t ∈ Icc 0 N,∫ u in (0)..N,κ t u ≤ M) (hcol : ∀ u ∈ Icc 0 N,∫ t in (0)..N,κ t u ≤ M)
    (f : H) : ∫ t in (0)..N,‖T t f‖^2 ≤ M*‖f‖^2 := by
  have cA : Continuous fun t => adjoint (T t) := (adjoint (𝕜:=ℝ) (E:=H) (F:=K)).continuous.comp hT
  have cTf : Continuous fun t => T t f := hT.clm_apply continuous_const
  have cg : Continuous fun t => adjoint (T t) (T t f) := cA.clm_apply cTf
  have ca : Continuous fun t => ‖T t f‖ := cTf.norm
  have hκt : ∀ u,Continuous fun t => κ t u := fun u => hκ.comp (continuous_id.prodMk continuous_const)
  have hκu : ∀ t,Continuous fun u => κ t u := fun t => hκ.comp (continuous_const.prodMk continuous_id)
  set I := ∫ t in (0)..N,‖T t f‖^2
  set w := ∫ t in (0)..N,adjoint (T t) (T t f)
  have hM : 0 ≤ M := (intervalIntegral.integral_nonneg hN fun u _ => hκ0 0 u).trans
    (hrow 0 ⟨le_rfl,hN⟩)
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hN fun t _ => sq_nonneg _
  -- `⟨f,w⟩=I`
  have hfw : ⟪f, w⟫=I := by
    have := (innerSL ℝ f).intervalIntegral_comp_comm (cg.intervalIntegrable (μ:=volume) 0 N)
    simp only [innerSL_apply_apply] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    beta_reduce
    rw [adjoint_inner_right,real_inner_self_eq_norm_sq]
  -- `‖w‖²≤∫∫κ(t,u)a(t)a(u)`
  have hTw : ∀ u,T u w=∫ t in (0)..N,(T u).comp (adjoint (T t)) (T t f) :=
    fun u => ((T u).intervalIntegral_comp_comm (cg.intervalIntegrable (μ:=volume) 0 N)).symm
  have cK : ∀ u,Continuous fun t => (T u).comp (adjoint (T t)) (T t f) := fun u =>
    (continuous_const.clm_comp cA).clm_apply cTf
  have hww : ‖w‖^2=∫ u in (0)..N,⟪T u f, T u w⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have := (innerSL ℝ w).intervalIntegral_comp_comm (cg.intervalIntegrable (μ:=volume) 0 N)
    simp only [innerSL_apply_apply] at this
    rw [real_inner_comm,← this]
    refine intervalIntegral.integral_congr fun u _ => ?_
    beta_reduce
    rw [real_inner_comm,adjoint_inner_left]
  have hin : ∀ u,⟪T u f, T u w⟫=∫ t in (0)..N,⟪T u f, (T u).comp (adjoint (T t)) (T t f)⟫ := by
    intro u
    rw [hTw u]
    have := (innerSL ℝ (T u f)).intervalIntegral_comp_comm ((cK u).intervalIntegrable (μ:=volume) 0 N)
    simpa only [innerSL_apply_apply] using this.symm
  have cF : Continuous (Function.uncurry fun t u => κ t u*‖T t f‖*‖T u f‖) :=
    (hκ.mul (ca.comp continuous_fst)).mul (ca.comp continuous_snd)
  have hpt : ∀ u ∈ Icc 0 N,⟪T u f, T u w⟫ ≤ ∫ t in (0)..N,κ t u*‖T t f‖*‖T u f‖ := by
    intro u hu
    rw [hin u]
    refine intervalIntegral.integral_mono_on hN ?_ ?_ fun t ht => ?_
    · exact (continuous_const.inner (cK u)).intervalIntegrable _ _
    · exact (((hκt u).mul ca).mul continuous_const).intervalIntegrable _ _
    · refine (real_inner_le_norm _ _).trans ?_
      calc ‖T u f‖*‖(T u).comp (adjoint (T t)) (T t f)‖ ≤ ‖T u f‖*(κ t u*‖T t f‖) :=
            mul_le_mul_of_nonneg_left ((le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hTT t ht u hu) (norm_nonneg _))) (norm_nonneg _)
        _ = κ t u*‖T t f‖*‖T u f‖ := by ring
  have cin : Continuous fun u => ⟪T u f, T u w⟫ := cTf.inner (hT.clm_apply continuous_const)
  have cIu : Continuous fun u => ∫ t in (0)..N,κ t u*‖T t f‖*‖T u f‖ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
      exact cF.comp (continuous_snd.prodMk continuous_fst)) 0 N
  have hw2 : ‖w‖^2 ≤ ∫ u in (0)..N,∫ t in (0)..N,κ t u*‖T t f‖*‖T u f‖ := by
    rw [hww]
    exact intervalIntegral.integral_mono_on hN (cin.intervalIntegrable _ _) (cIu.intervalIntegrable _ _) hpt
  -- AM-GM and Fubini
  have cA1 : Continuous (Function.uncurry fun t u => κ t u*‖T t f‖^2/2) :=
    ((hκ.mul ((ca.comp continuous_fst).pow 2)).div_const 2)
  have cA2 : Continuous (Function.uncurry fun t u => κ t u*‖T u f‖^2/2) :=
    ((hκ.mul ((ca.comp continuous_snd).pow 2)).div_const 2)
  have hamgm : ∫ u in (0)..N,∫ t in (0)..N,κ t u*‖T t f‖*‖T u f‖ ≤
      ∫ u in (0)..N,∫ t in (0)..N,(κ t u*‖T t f‖^2/2+κ t u*‖T u f‖^2/2) := by
    refine intervalIntegral.integral_mono_on hN (cIu.intervalIntegrable _ _) ?_ fun u _ => ?_
    · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
        exact (cA1.add cA2).comp (continuous_snd.prodMk continuous_fst)) 0 N).intervalIntegrable _ _
    · refine intervalIntegral.integral_mono_on hN ?_ ?_ fun t _ => ?_
      · exact ((cF.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
      · exact (((cA1.add cA2).comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
      · have := hκ0 t u
        nlinarith [mul_nonneg this (sq_nonneg (‖T t f‖-‖T u f‖))]
  have hsplit : ∫ u in (0)..N,∫ t in (0)..N,(κ t u*‖T t f‖^2/2+κ t u*‖T u f‖^2/2)=
      (∫ t in (0)..N,(∫ u in (0)..N,κ t u)*‖T t f‖^2)/2+
        (∫ u in (0)..N,(∫ t in (0)..N,κ t u)*‖T u f‖^2)/2 := by
    have e1 : ∀ u,∫ t in (0)..N,(κ t u*‖T t f‖^2/2+κ t u*‖T u f‖^2/2)=
        (∫ t in (0)..N,κ t u*‖T t f‖^2/2)+(∫ t in (0)..N,κ t u)*‖T u f‖^2/2 := by
      intro u
      rw [intervalIntegral.integral_add (f:=fun t => κ t u*‖T t f‖^2/2) (g:=fun t => κ t u*‖T u f‖^2/2)
        ((((hκt u).mul (ca.pow 2)).div_const 2).intervalIntegrable _ _)
        ((((hκt u).mul continuous_const).div_const 2).intervalIntegrable _ _)]
      congr 1
      rw [intervalIntegral.integral_div,intervalIntegral.integral_mul_const]
    simp_rw [e1]
    rw [intervalIntegral.integral_add]
    · rw [interval_swap hN _ cA1]
      congr 1
      · rw [← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun t _ => ?_
        beta_reduce
        rw [intervalIntegral.integral_div,intervalIntegral.integral_mul_const]
      · rw [← intervalIntegral.integral_div]
    · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
        exact cA1.comp (continuous_snd.prodMk continuous_fst)) 0 N).intervalIntegrable _ _
    · exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
        exact hκ.comp (continuous_snd.prodMk continuous_fst)) 0 N).mul (ca.pow 2) |>.div_const 2).intervalIntegrable _ _
  have hrowI : ∫ t in (0)..N,(∫ u in (0)..N,κ t u)*‖T t f‖^2 ≤ M*I := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hN ?_ ?_ fun t ht =>
      mul_le_mul_of_nonneg_right (hrow t ht) (sq_nonneg _)
    · exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hκ 0 N).mul
        (ca.pow 2)).intervalIntegrable _ _
    · exact (continuous_const.mul (ca.pow 2)).intervalIntegrable _ _
  have hcolI : ∫ u in (0)..N,(∫ t in (0)..N,κ t u)*‖T u f‖^2 ≤ M*I := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hN ?_ ?_ fun u hu =>
      mul_le_mul_of_nonneg_right (hcol u hu) (sq_nonneg _)
    · exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
        exact hκ.comp (continuous_snd.prodMk continuous_fst)) 0 N).mul (ca.pow 2)).intervalIntegrable _ _
    · exact (continuous_const.mul (ca.pow 2)).intervalIntegrable _ _
  have hwM : ‖w‖^2 ≤ M*I := by linarith
  -- conclude
  have h1 : I ≤ ‖f‖*‖w‖ := by rw [← hfw]; exact real_inner_le_norm _ _
  have h2 : I^2 ≤ ‖f‖^2*(M*I) := by
    have := mul_le_mul h1 h1 hI0 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hwM (sq_nonneg ‖f‖)]
  rcases hI0.lt_or_eq with hpos|hzero
  · nlinarith
  · rw [← hzero]; positivity

end SlabHeat3D.FiniteMin
