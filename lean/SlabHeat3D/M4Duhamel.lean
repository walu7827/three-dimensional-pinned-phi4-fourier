import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# M4: the Duhamel step of le:gr-read (iii)

growing.tex, proof of le:gr-read (iii):
> Write Duhamel's formula relative to `V^{(I)}`. The difference of generators
> contains only pairs meeting `I`, at most `C(j+1)` terms with a factor `ε`;
> by (ii) and Lemma le:gr-V its reading is at most `Cε(j+1)‖ϱ‖_{L¹}‖f‖` at
> every time. Square, integrate up to `h` and use `ε²h(j+1)^6≤c`.

Abstract form: for generators `B`, `B₀`, a reading `R`, the Duhamel formula
`e^{tB}v-e^{tB₀}v=∫_0^te^{(t-s)B₀}(B-B₀)e^{sB}v ds`; if
`‖Re^{sB₀}(B-B₀)‖≤ρ(s)` and `‖e^{sB}‖≤K` on `[0,h]`, then the reading moves by
at most `K‖v‖∫_0^hρ` at every time `t≤h`, and
`∫_0^h‖Re^{tB}v‖²≤2∫_0^h‖Re^{tB₀}v‖²+2h(K‖v‖∫_0^hρ)²`.
-/

namespace SlabHeat3D.FiniteMin
open intervalIntegral Set

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem exp_cont (B : V →L[ℝ] V) : Continuous fun t : ℝ => NormedSpace.exp (t • B) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const (𝕂:=ℝ) B t).continuousAt

/-- **Duhamel's formula.** -/
theorem exp_duhamel (B B₀ : V →L[ℝ] V) (t : ℝ) (v : V) :
    NormedSpace.exp (t • B) v-NormedSpace.exp (t • B₀) v=
      ∫ s in (0)..t,NormedSpace.exp ((t-s) • B₀) ((B-B₀) (NormedSpace.exp (s • B) v)) := by
  have hc : ∀ s,HasDerivAt (fun s : ℝ => NormedSpace.exp ((t-s) • B₀))
      ((-1:ℝ) • (NormedSpace.exp ((t-s) • B₀)*B₀)) s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const (𝕂:=ℝ) B₀ (t-s)
    have h2 : HasDerivAt (fun s : ℝ => t-s) (-1) s := by simpa using (hasDerivAt_id s).const_sub t
    exact h1.scomp s h2
  have hu : ∀ s,HasDerivAt (fun s : ℝ => NormedSpace.exp (s • B) v) (B (NormedSpace.exp (s • B) v)) s := by
    intro s
    exact (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const' (𝕂:=ℝ) B s)
  have hF : ∀ s,HasDerivAt (fun s => NormedSpace.exp ((t-s) • B₀) (NormedSpace.exp (s • B) v))
      (NormedSpace.exp ((t-s) • B₀) ((B-B₀) (NormedSpace.exp (s • B) v))) s := by
    intro s
    convert (hc s).clm_apply (hu s) using 1
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply',ContinuousLinearMap.sub_apply,
      map_sub]
    rw [neg_one_smul,sub_eq_neg_add]; rfl
  have cF : Continuous fun s => NormedSpace.exp ((t-s) • B₀) ((B-B₀) (NormedSpace.exp (s • B) v)) := by
    have c1 : Continuous fun s : ℝ => NormedSpace.exp ((t-s) • B₀) :=
      (exp_cont B₀).comp (continuous_const.sub continuous_id)
    have c2 : Continuous fun s : ℝ => (B-B₀) (NormedSpace.exp (s • B) v) :=
      (B-B₀).continuous.comp ((ContinuousLinearMap.apply ℝ V v).continuous.comp (exp_cont B))
    exact c1.clm_apply c2
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hF s) (cF.intervalIntegrable 0 t)]
  simp

/-- **The reading moves by at most `K‖v‖∫_0^hρ`.** -/
theorem duhamel_read (B B₀ : V →L[ℝ] V) (R : V →L[ℝ] W) {h K : ℝ} (ρ : ℝ → ℝ) (hρc : Continuous ρ)
    (hρ0 : ∀ s ∈ Icc 0 h,0 ≤ ρ s)
    (hρ : ∀ s ∈ Icc 0 h,‖R.comp (NormedSpace.exp (s • B₀) * (B-B₀))‖ ≤ ρ s)
    (hK : ∀ s ∈ Icc 0 h,‖NormedSpace.exp (s • B)‖ ≤ K) (v : V) {t : ℝ} (ht : t ∈ Icc 0 h) :
    ‖R (NormedSpace.exp (t • B) v)-R (NormedSpace.exp (t • B₀) v)‖ ≤ K*‖v‖*∫ s in (0)..h,ρ s := by
  rw [← map_sub,exp_duhamel,← ContinuousLinearMap.intervalIntegral_comp_comm]
  swap
  · have c1 : Continuous fun s : ℝ => NormedSpace.exp ((t-s) • B₀) :=
      (exp_cont B₀).comp (continuous_const.sub continuous_id)
    have c2 : Continuous fun s : ℝ => (B-B₀) (NormedSpace.exp (s • B) v) :=
      (B-B₀).continuous.comp ((ContinuousLinearMap.apply ℝ V v).continuous.comp (exp_cont B))
    exact (c1.clm_apply c2).intervalIntegrable 0 t
  have hbd : ∀ s ∈ Ioc (0:ℝ) t,‖R (NormedSpace.exp ((t-s) • B₀) ((B-B₀) (NormedSpace.exp (s • B) v)))‖ ≤
      ρ (t-s)*(K*‖v‖) := by
    intro s hs
    have hts : t-s ∈ Icc 0 h := ⟨by linarith [hs.2],by linarith [hs.1,ht.2]⟩
    have hsI : s ∈ Icc 0 h := ⟨hs.1.le,hs.2.trans ht.2⟩
    have e : R (NormedSpace.exp ((t-s) • B₀) ((B-B₀) (NormedSpace.exp (s • B) v)))=
        (R.comp (NormedSpace.exp ((t-s) • B₀) * (B-B₀))) (NormedSpace.exp (s • B) v) := rfl
    rw [e]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hρ _ hts) ?_ (norm_nonneg _) (hρ0 _ hts))
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hK s hsI) (norm_nonneg _))
  refine (norm_integral_le_of_norm_le ht.1 (Filter.Eventually.of_forall fun s hs => hbd s hs)
    ((hρc.comp (continuous_const.sub continuous_id)).mul continuous_const |>.intervalIntegrable 0 t)).trans ?_
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_sub_left (fun s => ρ s) t]
  simp only [sub_self,sub_zero]
  have hmono : ∫ s in (0)..t,ρ s ≤ ∫ s in (0)..h,ρ s := by
    refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_ (hρc.intervalIntegrable 0 h)
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs => ?_)
    exact hρ0 s ⟨hs.1.le,hs.2⟩
  have hK0 : 0 ≤ K*‖v‖ := by
    have := hK 0 ⟨le_rfl,(le_trans ht.1 ht.2)⟩
    exact mul_nonneg ((norm_nonneg _).trans this) (norm_nonneg _)
  nlinarith

/-- **The square-integrated form of le:gr-read (iii).** -/
theorem duhamel_read_sq (B B₀ : V →L[ℝ] V) (R : V →L[ℝ] W) {h K : ℝ} (hh : 0 ≤ h) (ρ : ℝ → ℝ)
    (hρc : Continuous ρ) (hρ0 : ∀ s ∈ Icc 0 h,0 ≤ ρ s)
    (hρ : ∀ s ∈ Icc 0 h,‖R.comp (NormedSpace.exp (s • B₀) * (B-B₀))‖ ≤ ρ s)
    (hK : ∀ s ∈ Icc 0 h,‖NormedSpace.exp (s • B)‖ ≤ K) (v : V) :
    ∫ t in (0)..h,‖R (NormedSpace.exp (t • B) v)‖^2 ≤
      2*(∫ t in (0)..h,‖R (NormedSpace.exp (t • B₀) v)‖^2)+2*h*(K*‖v‖*∫ s in (0)..h,ρ s)^2 := by
  set P := K*‖v‖*∫ s in (0)..h,ρ s
  have c : ∀ C : V →L[ℝ] V,Continuous fun t : ℝ => ‖R (NormedSpace.exp (t • C) v)‖^2 := fun C =>
    (R.continuous.comp ((ContinuousLinearMap.apply ℝ V v).continuous.comp (exp_cont C))).norm.pow 2
  have hpt : ∀ t ∈ Icc 0 h,‖R (NormedSpace.exp (t • B) v)‖^2 ≤
      2*‖R (NormedSpace.exp (t • B₀) v)‖^2+2*P^2 := by
    intro t ht
    have d := duhamel_read B B₀ R ρ hρc hρ0 hρ hK v ht
    have tri := norm_sub_norm_le (R (NormedSpace.exp (t • B) v)) (R (NormedSpace.exp (t • B₀) v))
    have hP : 0 ≤ P := (norm_nonneg _).trans d
    have h3 : ‖R (NormedSpace.exp (t • B) v)‖ ≤ ‖R (NormedSpace.exp (t • B₀) v)‖+P := by linarith
    nlinarith [norm_nonneg (R (NormedSpace.exp (t • B) v)),norm_nonneg (R (NormedSpace.exp (t • B₀) v)),
      sq_nonneg (‖R (NormedSpace.exp (t • B₀) v)‖-P)]
  calc ∫ t in (0)..h,‖R (NormedSpace.exp (t • B) v)‖^2
      ≤ ∫ t in (0)..h,(2*‖R (NormedSpace.exp (t • B₀) v)‖^2+2*P^2) :=
        intervalIntegral.integral_mono_on hh ((c B).intervalIntegrable _ _)
          ((continuous_const.mul (c B₀)).add continuous_const |>.intervalIntegrable _ _) hpt
    _ = _ := by
        rw [intervalIntegral.integral_add (f:=fun t => 2*‖R (NormedSpace.exp (t • B₀) v)‖^2) (g:=fun _ => 2*P^2)
          ((continuous_const.mul (c B₀)).intervalIntegrable _ _) intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
        simp; ring

end SlabHeat3D.FiniteMin
