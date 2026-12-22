import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# M4: the stationary two-time kernel (le:gr-read (i))

growing.tex, proof of le:gr-read (i):
> put the three linear quantities on three independent stationary harmonic
> paths; the two-time kernel of the reading is the entrywise product of three
> such matrices [...]. Schur's test in time and projection to the initial
> state give (i).

For a drift `A` with `A+Aᵀ=-2diag γ`, `γ≥0`, and `X(t)=e^{tA}`, this file
proves the dissipation identity
`X(t)c·X(t)c'+2∫_0^t∑γ(X(s)c)(X(s)c')ds=c·c'` (`flow_dissipation`) and the
stationary identity: for `t≤u`,
`X(u)c·X(t)c'+2∫_0^t∑γ(X(u-s)c)(X(t-s)c')ds=X(u-t)c·c'` (`flow_stationary`).
The left side is the covariance of the two readings on the stationary path,
split into the initial state (first term) and the noise (second term).
-/

namespace SlabHeat3D.FiniteMin
open Matrix MeasureTheory intervalIntegral
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `X(t)=e^{tA}` on `σ → ℝ`. -/
noncomputable def mflow (A : Matrix σ σ ℝ) (t : ℝ) : (σ → ℝ) →L[ℝ] (σ → ℝ) :=
  NormedSpace.exp (t • A.mulVecLin.toContinuousLinearMap)

theorem mflow_deriv (A : Matrix σ σ ℝ) (v : σ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => mflow A s v) (A *ᵥ mflow A t v) t := by
  simpa only [map_zero,add_zero,ContinuousLinearMap.mul_apply] using
    (hasDerivAt_exp_smul_const' A.mulVecLin.toContinuousLinearMap t).clm_apply (hasDerivAt_const t v)

theorem mflow_zero (A : Matrix σ σ ℝ) (v : σ → ℝ) : mflow A 0 v=v := by
  simp [mflow]

theorem mflow_add (A : Matrix σ σ ℝ) (a b : ℝ) (v : σ → ℝ) :
    mflow A (a+b) v=mflow A a (mflow A b v) := by
  let +nondep : NormedAlgebra ℚ ((σ → ℝ) →L[ℝ] (σ → ℝ)) := .restrictScalars ℚ ℝ _
  have hc : Commute (a • A.mulVecLin.toContinuousLinearMap) (b • A.mulVecLin.toContinuousLinearMap) :=
    ((Commute.refl _).smul_left a).smul_right b
  simp only [mflow,add_smul]
  rw [NormedSpace.exp_add_of_commute hc]; rfl

theorem mflow_continuous (A : Matrix σ σ ℝ) (v : σ → ℝ) : Continuous fun s => mflow A s v :=
  continuous_iff_continuousAt.2 fun t => (mflow_deriv A v t).continuousAt

theorem mflow_coord_continuous (A : Matrix σ σ ℝ) (v : σ → ℝ) (x : σ) :
    Continuous fun s => mflow A s v x :=
  (continuous_apply x).comp (mflow_continuous A v)

/-- The face dissipation `∑γ(X(s)c)(X(s)c')`. -/
noncomputable def noiseForm (γ : σ → ℝ) (v w : σ → ℝ) : ℝ := ∑ x,γ x*v x*w x

theorem dot_deriv (A : Matrix σ σ ℝ) (γ : σ → ℝ) (hA : A+Aᵀ=-2 • diagonal γ) (c c' : σ → ℝ) (s : ℝ) :
    HasDerivAt (fun r => mflow A r c ⬝ᵥ mflow A r c')
      (-2*noiseForm γ (mflow A s c) (mflow A s c')) s := by
  have a (x : σ) : HasDerivAt (fun r => mflow A r c x) ((A *ᵥ mflow A s c) x) s :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : σ => ℝ) x).hasFDerivAt.comp_hasDerivAt s (mflow_deriv A c s)
  have b (x : σ) : HasDerivAt (fun r => mflow A r c' x) ((A *ᵥ mflow A s c') x) s :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : σ => ℝ) x).hasFDerivAt.comp_hasDerivAt s (mflow_deriv A c' s)
  have H := HasDerivAt.fun_sum (u:=Finset.univ) (fun x _ => (a x).mul (b x))
  convert H using 1
  set p := mflow A s c
  set q := mflow A s c'
  rw [show (∑ i,((A *ᵥ p) i*q i+p i*(A *ᵥ q) i))=(A *ᵥ p) ⬝ᵥ q+p ⬝ᵥ (A *ᵥ q) by
    simp [dotProduct,Finset.sum_add_distrib]]
  have e : (A *ᵥ p) ⬝ᵥ q+p ⬝ᵥ (A *ᵥ q)=p ⬝ᵥ ((A+Aᵀ) *ᵥ q) := by
    rw [add_mulVec,dotProduct_add,dotProduct_mulVec p Aᵀ,vecMul_transpose,dotProduct_comm (A *ᵥ p),add_comm]
  rw [e,hA]
  simp only [noiseForm,dotProduct,smul_mulVec,mulVec_diagonal,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem noise_continuous (A : Matrix σ σ ℝ) (γ : σ → ℝ) (c c' : σ → ℝ) :
    Continuous fun s => noiseForm γ (mflow A s c) (mflow A s c') :=
  continuous_finset_sum _ fun x _ =>
    (continuous_const.mul (mflow_coord_continuous A c x)).mul (mflow_coord_continuous A c' x)

/-- **The dissipation identity.** -/
theorem flow_dissipation (A : Matrix σ σ ℝ) (γ : σ → ℝ) (hA : A+Aᵀ=-2 • diagonal γ)
    (c c' : σ → ℝ) (t : ℝ) :
    mflow A t c ⬝ᵥ mflow A t c'+2*∫ s in (0)..t,noiseForm γ (mflow A s c) (mflow A s c')=c ⬝ᵥ c' := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
    (fun s _ => dot_deriv A γ hA c c' s)
    ((continuous_const.mul (noise_continuous A γ c c')).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  simp only [mflow_zero] at h
  linarith

/-- **The stationary identity.** For `t≤u`, initial-state part plus noise part
of the two-time covariance is `X(u-t)c·c'`. -/
theorem flow_stationary (A : Matrix σ σ ℝ) (γ : σ → ℝ) (hA : A+Aᵀ=-2 • diagonal γ)
    (c c' : σ → ℝ) (t u : ℝ) :
    mflow A u c ⬝ᵥ mflow A t c'+2*∫ s in (0)..t,noiseForm γ (mflow A (u-s) c) (mflow A (t-s) c')=
      mflow A (u-t) c ⬝ᵥ c' := by
  have h := flow_dissipation A γ hA (mflow A (u-t) c) c' t
  have e1 : mflow A t (mflow A (u-t) c)=mflow A u c := by rw [← mflow_add]; congr 1; ring
  rw [e1] at h
  rw [← h]
  congr 2
  have e2 : ∀ s,noiseForm γ (mflow A (t-s) (mflow A (u-t) c)) (mflow A (t-s) c')=
      noiseForm γ (mflow A (u-s) c) (mflow A (t-s) c') := fun s => by
    rw [← mflow_add]; congr 2; ring
  have := intervalIntegral.integral_comp_sub_left
    (fun s => noiseForm γ (mflow A s (mflow A (u-t) c)) (mflow A s c')) t (a:=0) (b:=t)
  simp only [sub_self,sub_zero,e2] at this
  exact this

/-! ### The dilation: noise time extended to `[-1,N]` -/

/-- One leg on the stationary path: for `s≤0` the initial-state part `X(u)c`,
for `0<s≤u` the noise part `√(2γ)X(u-s)c`, and zero after. -/
noncomputable def dil (A : Matrix σ σ ℝ) (γ : σ → ℝ) (c : σ → ℝ) (u s : ℝ) (x : σ) : ℝ :=
  if s ≤ 0 then mflow A u c x else if s ≤ u then Real.sqrt (2*γ x)*mflow A (u-s) c x else 0

theorem dil_measurable (A : Matrix σ σ ℝ) (γ : σ → ℝ) (c : σ → ℝ) (x : σ) :
    Measurable fun p : ℝ × ℝ => dil A γ c p.1 p.2 x := by
  unfold dil
  refine Measurable.ite (measurableSet_le measurable_snd measurable_const)
    ((mflow_coord_continuous A c x).measurable.comp measurable_fst) ?_
  refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
  exact (continuous_const.mul ((mflow_coord_continuous A c x).comp
    (continuous_fst.sub continuous_snd))).measurable

theorem dil_bound (A : Matrix σ σ ℝ) (γ : σ → ℝ) (c : σ → ℝ) (N : ℝ) :
    ∃ B,0 ≤ B ∧ ∀ u ∈ Set.Icc 0 N,∀ s,s ≤ N → ∀ x,|dil A γ c u s x| ≤ B := by
  obtain ⟨b,hb⟩ := (isCompact_Icc (a:=-(|N|+1)) (b:=|N|+1)).exists_bound_of_continuousOn
    (mflow_continuous A c).continuousOn
  set G := ∑ x,Real.sqrt (2*γ x)
  have hG : ∀ x,Real.sqrt (2*γ x) ≤ G := fun x =>
    Finset.single_le_sum (f:=fun x => Real.sqrt (2*γ x)) (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ x)
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hcoord : ∀ r ∈ Set.Icc (-(|N|+1)) (|N|+1),∀ x,|mflow A r c x| ≤ max b 0 := fun r hr x =>
    ((norm_le_pi_norm (mflow A r c) x).trans (hb r hr)).trans (le_max_left _ _)
  refine ⟨max b 0*(1+G),by positivity,fun u hu s hs x => ?_⟩
  have hN := le_abs_self N
  unfold dil
  split_ifs with h1 h2
  · have := hcoord u ⟨by linarith [hu.1,abs_nonneg N],by linarith [hu.2]⟩ x
    nlinarith [le_max_right b 0]
  · have h3 := hcoord (u-s) ⟨by linarith [hu.1,abs_nonneg N],by linarith [hu.2]⟩ x
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have := hG x
    have := le_max_right b 0
    nlinarith [abs_nonneg (mflow A (u-s) c x),Real.sqrt_nonneg (2*γ x)]
  · simp; positivity

/-- A measurable function bounded on `[a,b]` is interval integrable. -/
theorem intervalIntegrable_of_bound {f : ℝ → ℝ} (hf : Measurable f) {a b B : ℝ} (hab : a ≤ b)
    (hB : ∀ s ∈ Set.Ioc a b,|f s| ≤ B) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine IntegrableOn.of_bound (by simp) hf.aestronglyMeasurable B ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Filter.Eventually.of_forall fun s hs => by simpa using hB s hs

/-- **The leg kernel.** For `0≤t≤u≤N`, the Gram integral of the dilation is the
stationary entry `X(u-t)c·c'`. -/
theorem leg_kernel (A : Matrix σ σ ℝ) (γ : σ → ℝ) (hA : A+Aᵀ=-2 • diagonal γ) (hγ : ∀ x,0 ≤ γ x)
    (c c' : σ → ℝ) {t u N : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (huN : u ≤ N) :
    ∫ s in (-1)..N,∑ x,dil A γ c u s x*dil A γ c' t s x=mflow A (u-t) c ⬝ᵥ c' := by
  obtain ⟨B,hB0,hB⟩ := dil_bound A γ c N
  obtain ⟨B',hB0',hB'⟩ := dil_bound A γ c' N
  have meas : Measurable fun s => ∑ x,dil A γ c u s x*dil A γ c' t s x :=
    Finset.measurable_sum _ fun x _ =>
      ((dil_measurable A γ c x).comp (measurable_const.prodMk measurable_id)).mul
        ((dil_measurable A γ c' x).comp (measurable_const.prodMk measurable_id))
  have ii : ∀ a b,-1 ≤ a → a ≤ b → b ≤ N →
      IntervalIntegrable (fun s => ∑ x,dil A γ c u s x*dil A γ c' t s x) volume a b := by
    intro a b ha hab hb
    refine intervalIntegrable_of_bound meas hab (B:=Fintype.card σ*(B*B')) fun s hs => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : (Fintype.card σ:ℝ)*(B*B')=∑ _x : σ,B*B' := by simp
    rw [this]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul]
    exact mul_le_mul (hB u ⟨ht.trans htu,huN⟩ s (by linarith [hs.2]) x)
      (hB' t ⟨ht,htu.trans huN⟩ s (by linarith [hs.2]) x) (abs_nonneg _) hB0
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=0) (ii _ _ le_rfl (by norm_num) (by linarith))
    (ii _ _ (by norm_num) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (b:=t) (ii _ _ (by norm_num) ht (by linarith))
      (ii _ _ (by linarith) (by linarith) le_rfl)]
  have e1 : ∫ s in (-1)..0,∑ x,dil A γ c u s x*dil A γ c' t s x=mflow A u c ⬝ᵥ mflow A t c' := by
    rw [intervalIntegral.integral_congr_ae (g:=fun _ => mflow A u c ⬝ᵥ mflow A t c') ?_]
    · simp
    · refine Filter.Eventually.of_forall fun s hs => ?_
      rw [Set.uIoc_of_le (by norm_num)] at hs
      simp only [dil,if_pos hs.2,dotProduct]
  have e2 : ∫ s in (0)..t,∑ x,dil A γ c u s x*dil A γ c' t s x=
      2*∫ s in (0)..t,noiseForm γ (mflow A (u-s) c) (mflow A (t-s) c') := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
    rw [Set.uIoc_of_le ht] at hs
    simp only [dil,if_neg (not_le.2 hs.1),if_pos (hs.2.trans htu),if_pos hs.2,noiseForm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := Real.mul_self_sqrt (show 0 ≤ 2*γ x by linarith [hγ x])
    linear_combination (mflow A (u-s) c x*mflow A (t-s) c' x)*this
  have e3 : ∫ s in t..N,∑ x,dil A γ c u s x*dil A γ c' t s x=0 := by
    rw [intervalIntegral.integral_congr_ae (g:=fun _ => (0:ℝ)) ?_]
    · simp
    · refine Filter.Eventually.of_forall fun s hs => ?_
      rw [Set.uIoc_of_le (htu.trans huN)] at hs
      simp [dil,if_neg (not_le.2 (ht.trans_lt hs.1)),if_neg (not_le.2 hs.1)]
  rw [e1,e2,e3,add_zero,flow_stationary A γ hA]

/-! ### Clamped dilation and the `m`-leg box identity -/

noncomputable def clampU (N u : ℝ) : ℝ := max 0 (min u N)
noncomputable def clampS (N s : ℝ) : ℝ := max (-1) (min s N)

theorem clampU_cont (N : ℝ) : Continuous (clampU N) :=
  continuous_const.max (continuous_id.min continuous_const)
theorem clampS_cont (N : ℝ) : Continuous (clampS N) :=
  continuous_const.max (continuous_id.min continuous_const)
theorem clampU_mem {N : ℝ} (hN : 0 ≤ N) (u : ℝ) : clampU N u ∈ Set.Icc 0 N :=
  ⟨le_max_left _ _,max_le hN (min_le_right _ _)⟩
theorem clampS_le {N : ℝ} (hN : 0 ≤ N) (s : ℝ) : clampS N s ≤ N :=
  max_le (by linarith) (min_le_right _ _)
theorem clampU_of_mem {N u : ℝ} (h : u ∈ Set.Icc 0 N) : clampU N u=u := by
  simp [clampU,min_eq_left h.2,max_eq_right h.1]
theorem clampS_of_mem {N s : ℝ} (h : s ∈ Set.Icc (-1) N) : clampS N s=s := by
  simp [clampS,min_eq_left h.2,max_eq_right h.1]

noncomputable def dilc (A : Matrix σ σ ℝ) (γ : σ → ℝ) (N : ℝ) (c : σ → ℝ) (u s : ℝ) (x : σ) : ℝ :=
  dil A γ c (clampU N u) (clampS N s) x

theorem dilc_measurable (A : Matrix σ σ ℝ) (γ : σ → ℝ) (N : ℝ) (c : σ → ℝ) (x : σ) :
    Measurable fun p : ℝ × ℝ => dilc A γ N c p.1 p.2 x :=
  (dil_measurable A γ c x).comp (((clampU_cont N).measurable.comp measurable_fst).prodMk
    ((clampS_cont N).measurable.comp measurable_snd))

theorem dilc_bound (A : Matrix σ σ ℝ) (γ : σ → ℝ) {N : ℝ} (hN : 0 ≤ N) (c : σ → ℝ) :
    ∃ B,0 ≤ B ∧ ∀ u s x,|dilc A γ N c u s x| ≤ B := by
  obtain ⟨B,hB0,hB⟩ := dil_bound A γ c N
  exact ⟨B,hB0,fun u s x => hB _ (clampU_mem hN u) _ (clampS_le hN s) x⟩

variable {ι : Type*} [Fintype ι]

theorem uniform_bound_of_finite {κ : Type*} [Fintype κ] (f : κ → ℝ → ℝ) (h : ∀ k,∃ B,∀ u,|f k u| ≤ B) :
    ∃ B,0 ≤ B ∧ ∀ k u,|f k u| ≤ B := by
  choose b hb using h
  refine ⟨∑ k,|b k|,Finset.sum_nonneg fun _ _ => abs_nonneg _,fun k u => (hb k u).trans ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f:=fun k => |b k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ k))

theorem clamp_comp_bound {N : ℝ} (hN : 0 ≤ N) (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ B,∀ u,|f (clampU N u)| ≤ B := by
  obtain ⟨b,hb⟩ := (isCompact_Icc (a:=0) (b:=N)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨b,fun u => by simpa using hb _ (clampU_mem hN u)⟩

section box
variable (A : Matrix σ σ ℝ) (γ : σ → ℝ) (N : ℝ) {m : ℕ} (c : Fin m → ι → σ → ℝ) (a : ι → ℝ → ℝ)

/-- The leg integrand at noise times `s`. -/
noncomputable def boxF (x : Fin m → σ) (s : Fin m → ℝ) (u : ℝ) : ℝ :=
  ∑ i,a i (clampU N u)*∏ k,dilc A γ N (c k i) u (s k) (x k)

/-- The Gram integrand of `boxF` at two times. -/
noncomputable def boxH (s : Fin m → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ x,boxF A γ N c a x s z.1*boxF A γ N c a x s z.2

/-- The one-leg Gram integrand at noise time `y`. -/
noncomputable def legG (k : Fin m) (i i' : ι) (z : ℝ × ℝ) (y : ℝ) : ℝ :=
  ∑ w,dilc A γ N (c k i) z.1 y w*dilc A γ N (c k i') z.2 y w

variable {A γ N c a}

theorem boxF_measurable (ha : ∀ i,Continuous (a i)) (x : Fin m → σ) :
    Measurable fun p : (Fin m → ℝ) × ℝ => boxF A γ N c a x p.1 p.2 := by
  unfold boxF
  refine Finset.measurable_sum _ fun i _ => ?_
  refine (((ha i).comp (clampU_cont N)).measurable.comp measurable_snd).mul ?_
  refine Finset.measurable_prod _ fun k _ => ?_
  exact (dilc_measurable A γ N (c k i) (x k)).comp
    (measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst))

theorem boxF_bound (hN : 0 ≤ N) (ha : ∀ i,Continuous (a i)) :
    ∃ K,0 ≤ K ∧ ∀ x s u,|boxF A γ N c a x s u| ≤ K := by
  obtain ⟨Ab,hAb0,hAb⟩ := uniform_bound_of_finite (fun i u => a i (clampU N u))
    fun i => clamp_comp_bound hN _ (ha i)
  choose Bf hBf0 hBf using fun p : Fin m × ι => dilc_bound A γ hN (c p.1 p.2)
  set B := ∑ p,Bf p
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun p _ => hBf0 p
  have hBp : ∀ p,Bf p ≤ B := fun p =>
    Finset.single_le_sum (f:=Bf) (fun p _ => hBf0 p) (Finset.mem_univ p)
  refine ⟨Fintype.card ι*(Ab*B^m),by positivity,fun x s u => ?_⟩
  unfold boxF
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : (Fintype.card ι:ℝ)*(Ab*B^m)=∑ _i : ι,Ab*B^m := by simp
  rw [this]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,Finset.abs_prod]
  refine mul_le_mul (hAb i u) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) hAb0
  calc ∏ k,|dilc A γ N (c k i) u (s k) (x k)| ≤ ∏ _k : Fin m,B :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => (hBf (k,i) _ _ _).trans (hBp _)
    _ = B^m := by simp

theorem integrable_of_meas_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ x,|f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hB x)

theorem dilc_unif (hN : 0 ≤ N) : ∃ B,0 ≤ B ∧ ∀ k i u s w,|dilc A γ N (c k i) u s w| ≤ B := by
  choose Bf hBf0 hBf using fun p : Fin m × ι => dilc_bound A γ hN (c p.1 p.2)
  refine ⟨∑ p,Bf p,Finset.sum_nonneg fun p _ => hBf0 p,fun k i u s w => (hBf (k,i) u s w).trans ?_⟩
  exact Finset.single_le_sum (f:=Bf) (fun p _ => hBf0 p) (Finset.mem_univ (k,i))

theorem legG_measurable (k : Fin m) (i i' : ι) (z : ℝ × ℝ) :
    Measurable fun y => legG A γ N c k i i' z y :=
  Finset.measurable_sum _ fun w _ =>
    ((dilc_measurable A γ N (c k i) w).comp (measurable_const.prodMk measurable_id)).mul
      ((dilc_measurable A γ N (c k i') w).comp (measurable_const.prodMk measurable_id))

theorem legG_bound (hN : 0 ≤ N) : ∃ B,∀ k i i' z y,|legG A γ N c k i i' z y| ≤ B := by
  obtain ⟨B,hB0,hB⟩ := dilc_unif (A:=A) (γ:=γ) (c:=c) hN
  refine ⟨Fintype.card σ*(B*B),fun k i i' z y => ?_⟩
  unfold legG
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : (Fintype.card σ:ℝ)*(B*B)=∑ _w : σ,B*B := by simp
  rw [this]
  exact Finset.sum_le_sum fun w _ => by
    rw [abs_mul]; exact mul_le_mul (hB _ _ _ _ _) (hB _ _ _ _ _) (abs_nonneg _) hB0

local notation "νN" => (volume.restrict (Set.Ioc (-1:ℝ) N))
local notation "μN" => (volume.restrict (Set.Ioc (0:ℝ) N))

theorem boxH_integrable (hN : 0 ≤ N) (ha : ∀ i,Continuous (a i)) :
    Integrable (Function.uncurry (boxH A γ N c a))
      ((Measure.pi fun _ : Fin m => νN).prod (Measure.prod μN μN)) := by
  obtain ⟨K,hK0,hK⟩ := boxF_bound (A:=A) (γ:=γ) (c:=c) hN ha
  refine integrable_of_meas_bound ?_ (Fintype.card (Fin m → σ)*(K*K)) fun p => ?_
  · exact Finset.measurable_sum _ fun x _ =>
      ((boxF_measurable ha x).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        ((boxF_measurable ha x).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  · simp only [Function.uncurry,boxH]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : (Fintype.card (Fin m → σ):ℝ)*(K*K)=∑ _x : Fin m → σ,K*K := by simp
    rw [this]
    exact Finset.sum_le_sum fun x _ => by
      rw [abs_mul]; exact mul_le_mul (hK _ _ _) (hK _ _ _) (abs_nonneg _) hK0

/-- Step 1: the squared norm of the time integral is a two-time integral. -/
theorem box_sq (hN : 0 ≤ N) (ha : ∀ i,Continuous (a i)) (s : Fin m → ℝ) :
    ∑ x,(∫ u,boxF A γ N c a x s u ∂μN)^2=∫ z,boxH A γ N c a s z ∂(Measure.prod μN μN) := by
  obtain ⟨K,hK0,hK⟩ := boxF_bound (A:=A) (γ:=γ) (c:=c) hN ha
  have mF : ∀ x,Measurable fun u => boxF A γ N c a x s u := fun x =>
    (boxF_measurable ha x).comp (measurable_const.prodMk measurable_id)
  unfold boxH
  rw [MeasureTheory.integral_finset_sum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [sq,← integral_prod_mul]
  · intro x _
    refine integrable_of_meas_bound (((mF x).comp measurable_fst).mul ((mF x).comp measurable_snd))
      (K*K) fun z => ?_
    rw [abs_mul]; exact mul_le_mul (hK _ _ _) (hK _ _ _) (abs_nonneg _) hK0

/-- Step 3: the noise-time integral factorizes over the legs. -/
theorem box_inner (hN : 0 ≤ N) (z : ℝ × ℝ) :
    ∫ s,boxH A γ N c a s z ∂(Measure.pi fun _ : Fin m => νN)=
      ∑ i,∑ i',a i (clampU N z.1)*a i' (clampU N z.2)*∏ k,∫ y,legG A γ N c k i i' z y ∂νN := by
  have hx : ∀ s,boxH A γ N c a s z=
      ∑ i,∑ i',a i (clampU N z.1)*a i' (clampU N z.2)*∏ k,legG A γ N c k i i' z (s k) := by
    intro s
    simp only [boxH,boxF,Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [legG,Fintype.prod_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  obtain ⟨B,hB⟩ := legG_bound (A:=A) (γ:=γ) (c:=c) hN
  have hint : ∀ i i',Integrable (fun s : Fin m → ℝ => ∏ k,legG A γ N c k i i' z (s k))
      (Measure.pi fun _ : Fin m => νN) := by
    intro i i'
    refine integrable_of_meas_bound (Finset.measurable_prod _ fun k _ =>
      (legG_measurable k i i' z).comp (measurable_pi_apply k)) (∏ _k : Fin m,B) fun s => ?_
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => hB _ _ _ _ _
  simp_rw [hx]
  rw [MeasureTheory.integral_finset_sum _ fun i _ => integrable_finset_sum _ fun i' _ => (hint i i').const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_finset_sum _ fun i' _ => (hint i i').const_mul _]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [MeasureTheory.integral_const_mul,integral_fintype_prod_eq_prod (f:=fun k y => legG A γ N c k i i' z y)]

/-- **The box identity.** -/
theorem box_main (hN : 0 ≤ N) (ha : ∀ i,Continuous (a i)) :
    ∫ s,(∑ x,(∫ u,boxF A γ N c a x s u ∂μN)^2) ∂(Measure.pi fun _ : Fin m => νN)=
      ∫ z,(∑ i,∑ i',a i (clampU N z.1)*a i' (clampU N z.2)*∏ k,∫ y,legG A γ N c k i i' z y ∂νN)
        ∂(Measure.prod μN μN) := by
  simp_rw [box_sq hN ha]
  rw [integral_integral_swap (boxH_integrable hN ha)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => box_inner hN z)

/-- **The initial-state block.** On `s∈(-1,0]^m` every leg is in its initial-state
branch, so the box integral dominates the squared norm of the initial-state
reading. -/
theorem box_G (hN : 0 ≤ N) (ha : ∀ i,Continuous (a i)) :
    ∑ x : Fin m → σ,(∫ u,∑ i,a i (clampU N u)*∏ k,mflow A (clampU N u) (c k i) (x k) ∂μN)^2 ≤
      ∫ s,(∑ x,(∫ u,boxF A γ N c a x s u ∂μN)^2) ∂(Measure.pi fun _ : Fin m => νN) := by
  set S₀ : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Ioc (-1) 0
  have hint : Integrable (fun s => ∑ x,(∫ u,boxF A γ N c a x s u ∂μN)^2)
      (Measure.pi fun _ : Fin m => νN) := by
    simp_rw [box_sq hN ha]
    exact (boxH_integrable hN ha).integral_prod_left
  have hconst : ∀ s ∈ S₀,(∑ x,(∫ u,boxF A γ N c a x s u ∂μN)^2)=
      ∑ x : Fin m → σ,(∫ u,∑ i,a i (clampU N u)*∏ k,mflow A (clampU N u) (c k i) (x k) ∂μN)^2 := by
    intro s hs
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 2; funext u
    simp only [boxF,dilc,dil]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    have hk := hs k (Set.mem_univ k)
    rw [clampS_of_mem ⟨hk.1.le,hk.2.trans hN⟩,if_pos hk.2]
  have hmeas : (Measure.pi fun _ : Fin m => νN).real S₀=1 := by
    simp only [Measure.real,S₀,Measure.pi_pi]
    have : ∀ _k : Fin m,νN (Set.Ioc (-1) 0)=1 := fun _ => by
      rw [Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.2 (Set.Ioc_subset_Ioc_right hN),Real.volume_Ioc]; norm_num
    rw [Finset.prod_congr rfl fun k _ => this k]
    simp
  calc _ = ∫ s in S₀,(∑ x,(∫ u,boxF A γ N c a x s u ∂μN)^2) ∂(Measure.pi fun _ : Fin m => νN) := by
        rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) hconst,
          setIntegral_const,hmeas,one_smul]
    _ ≤ _ := setIntegral_le_integral hint (Filter.Eventually.of_forall fun s =>
        Finset.sum_nonneg fun x _ => sq_nonneg _)

end box


end SlabHeat3D.FiniteMin
