import SlabHeat3D.M4Ret2FrzN
import Mathlib.Analysis.Analytic.Binomial

/-!
# M4, le:dir-return second line: the dispersive bound on the weighted legs

directional.tex, proof of le:dir-return: "the diagonal real part is now the half-line integral of a
convolution of three weighted amplitudes `\sum_σa_σe^{iσtΩ}/(2Ω^2)`; the dispersive bound gives an
integrable tail". The weights are `1`, `Ω^2T_E` and `-sΩT_O` with trigonometric `T_E,T_O`. A finite
Fourier sum of coefficient mass `N` carries the bare dispersive bound with the factor `N` (`frep_decay`),
and so does an `ℓ^1`-convergent series of them (`series_decay`). `Ω=\sqrt m(1+w)^{1/2}` with
`m=ν^2+6` and the trigonometric `w=-\frac2m\sum_i\cos k_i`, `|w|≤6/m<1`, so the binomial series puts
`ΩT_O` in this class (`om_series`); hence `LegDecay` for each weight (`legDecay_om`, `legDecay_frep`).
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real NNReal ENNReal ComplexConjugate

/-- A finite Fourier sum of coefficient mass at most `N`. -/
def FRep (N : ℝ) (g : SlabWave → ℂ) : Prop :=
  ∃ (κ : Type) (F : Finset κ) (c : κ → ℂ) (q : κ → RelativeStep),
    (∀ k,g k=∑ i ∈ F,c i*stepWave (q i) k) ∧ ∑ i ∈ F,‖c i‖ ≤ N

theorem stepWave_add' (a b : RelativeStep) (k : SlabWave) : stepWave (a+b) k=stepWave a k*stepWave b k := by
  simp only [stepWave,Prod.fst_add,Prod.snd_add,fourier_add]; ring

theorem stepWave_zero' (k : SlabWave) : stepWave 0 k=1 := by
  simp [stepWave]

theorem frep_nonneg {N : ℝ} {g : SlabWave → ℂ} (h : FRep N g) : 0 ≤ N := by
  obtain ⟨κ,F,c,q,-,hN⟩ := h
  exact (sum_nonneg fun i _ => norm_nonneg _).trans hN

theorem frep_mono {N N' : ℝ} {g : SlabWave → ℂ} (h : FRep N g) (hN : N ≤ N') : FRep N' g := by
  obtain ⟨κ,F,c,q,e,b⟩ := h; exact ⟨κ,F,c,q,e,b.trans hN⟩

theorem frep_const (a : ℂ) : FRep ‖a‖ (fun _ => a) :=
  ⟨Unit,{()},fun _ => a,fun _ => 0,fun k => by simp [stepWave_zero'],by simp⟩

theorem frep_step (a : ℂ) (q : RelativeStep) : FRep ‖a‖ (fun k => a*stepWave q k) :=
  ⟨Unit,{()},fun _ => a,fun _ => q,fun k => by simp,by simp⟩

theorem frep_add {N N' : ℝ} {g g' : SlabWave → ℂ} (h : FRep N g) (h' : FRep N' g') :
    FRep (N+N') (fun k => g k+g' k) := by
  obtain ⟨κ,F,c,q,e,b⟩ := h
  obtain ⟨κ',F',c',q',e',b'⟩ := h'
  refine ⟨κ ⊕ κ',F.disjSum F',Sum.elim c c',Sum.elim q q',fun k => ?_,?_⟩
  · show g k+g' k=_
    rw [sum_disjSum,e k,e' k]; simp
  · rw [sum_disjSum]; simp only [Sum.elim_inl,Sum.elim_inr]; linarith

theorem frep_mul {N N' : ℝ} {g g' : SlabWave → ℂ} (h : FRep N g) (h' : FRep N' g') :
    FRep (N*N') (fun k => g k*g' k) := by
  obtain ⟨κ,F,c,q,e,b⟩ := h
  obtain ⟨κ',F',c',q',e',b'⟩ := h'
  refine ⟨κ × κ',F ×ˢ F',fun p => c p.1*c' p.2,fun p => q p.1+q' p.2,fun k => ?_,?_⟩
  · show g k*g' k=_
    rw [e k,e' k,sum_mul_sum,← sum_product']
    exact sum_congr rfl fun p _ => by simp only; rw [stepWave_add']; ring
  · have : ∑ x ∈ F ×ˢ F',‖c x.1*c' x.2‖=∑ x ∈ F ×ˢ F',‖c x.1‖*‖c' x.2‖ :=
      sum_congr rfl fun p _ => norm_mul _ _
    simp only
    rw [this,sum_product]; simp only; rw [← sum_mul_sum]
    have h0 : 0 ≤ ∑ i ∈ F,‖c i‖ := sum_nonneg fun _ _ => norm_nonneg _
    have h0' : 0 ≤ ∑ i ∈ F',‖c' i‖ := sum_nonneg fun _ _ => norm_nonneg _
    exact mul_le_mul b b' h0' (h0.trans b)

theorem frep_pow {N : ℝ} {g : SlabWave → ℂ} (h : FRep N g) (j : ℕ) : FRep (N^j) (fun k => g k^j) := by
  induction j with
  | zero => simpa using frep_const 1
  | succ j ih => simpa [pow_succ] using frep_mul ih h

theorem frep_bound {N : ℝ} {g : SlabWave → ℂ} (h : FRep N g) (k : SlabWave) : ‖g k‖ ≤ N := by
  obtain ⟨κ,F,c,q,e,b⟩ := h
  rw [e k]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun i _ => ?_) b)
  rw [norm_mul,wave_unit205,mul_one]

theorem frep_cont {N : ℝ} {g : SlabWave → ℂ} (h : FRep N g) : Continuous g := by
  obtain ⟨κ,F,c,q,e,b⟩ := h
  have : g=fun k => ∑ i ∈ F,c i*stepWave (q i) k := funext e
  rw [this]
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (by unfold stepWave; fun_prop)

theorem frep_pw {T : SlabWave → ℝ} (h : PWSum T) : ∃ N,FRep N (fun k => (T k:ℂ)) := by
  obtain ⟨κ,F,c,q,e⟩ := h
  refine ⟨∑ i ∈ F,‖c i‖,κ,F,c,q,fun k => ?_,le_rfl⟩
  show (T k:ℂ)=_
  rw [e k]; exact sum_congr rfl fun i _ => by simp only [pw,stepWave]; ring

theorem bare_dm {ν : ℝ} (hν : 0<ν) :
    ∃ C : ℝ,0<C ∧ ∀ t : ℝ,0 ≤ t → ∀ b h',‖∫ k,bareWeightedLeg ν t b k*conj (stepWave h' k) ∂waveLaw‖ ≤
      C*(1+t)^(-(7:ℝ)/6) := by
  obtain ⟨C,Cp,d⟩ := bare_weighted_decay hν
  refine ⟨C,Cp,fun t ht b h' => ?_⟩
  have hw := dispersion_weight_pos ht
  have e1 : (1+t)^(-(7:ℝ)/6)=(dispersionWeight t)⁻¹ := by
    rw [dispersionWeight,neg_div,Real.rpow_neg (by linarith)]
  rw [e1,← div_eq_mul_inv,le_div_iff₀ hw,mul_comm]; exact d t ht b h'

/-- **One finite Fourier sum against the bare amplitude.** -/
theorem frep_int {ν : ℝ} (hν : 0<ν) {C t : ℝ} (ht : 0 ≤ t) {b : Bool}
    (dm : ∀ h',‖∫ k,bareWeightedLeg ν t b k*conj (stepWave h' k) ∂waveLaw‖ ≤ C*(1+t)^(-(7:ℝ)/6))
    {N : ℝ} {P : SlabWave → ℂ} (hP : FRep N P) (h : RelativeStep) :
    ‖∫ k,P k*(bareWeightedLeg ν t b k*conj (stepWave h k)) ∂waveLaw‖ ≤ N*(C*(1+t)^(-(7:ℝ)/6)) := by
  obtain ⟨κ,F,c,q,e,hN⟩ := hP
  have cb := bare_weighted_cont hν t b
  have ex : (∫ k,P k*(bareWeightedLeg ν t b k*conj (stepWave h k)) ∂waveLaw)=
      ∑ i ∈ F,c i*∫ k,bareWeightedLeg ν t b k*conj (stepWave (h-q i) k) ∂waveLaw := by
    simp only [e,sum_mul]
    rw [integral_finset_sum]
    · refine sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      congr 1; funext k
      simp only [conj_step,neg_sub]
      rw [show q i-h=q i+(-h) by abel,stepWave_add']; ring
    · intro i _
      exact (show Continuous fun k => c i*stepWave (q i) k*(bareWeightedLeg ν t b k*conj (stepWave h k)) by
        unfold stepWave; fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ex]
  have hC : 0 ≤ C*(1+t)^(-(7:ℝ)/6) := (norm_nonneg _).trans (dm 0)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ F,‖c i*∫ k,bareWeightedLeg ν t b k*conj (stepWave (h-q i) k) ∂waveLaw‖
      ≤ ∑ i ∈ F,‖c i‖*(C*(1+t)^(-(7:ℝ)/6)) := sum_le_sum fun i _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (dm _) (norm_nonneg _)
    _ = (∑ i ∈ F,‖c i‖)*(C*(1+t)^(-(7:ℝ)/6)) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hN hC

/-- **The dispersive bound for an `ℓ^1` series of finite Fourier sums.** -/
theorem series_decay {ν : ℝ} (hν : 0<ν) :
    ∃ C : ℝ,0<C ∧ ∀ {a : ℕ → ℂ} {P : ℕ → SlabWave → ℂ} {N : ℕ → ℝ} {g : SlabWave → ℂ},
      (∀ j,FRep (N j) (P j)) → Summable (fun j => ‖a j‖*N j) → (∀ k,HasSum (fun j => a j*P j k) (g k)) →
      ∀ b (t : ℝ),0 ≤ t → ∀ h,‖localCoefficient (slink ν b g t) 0 h‖ ≤ (∑' j,‖a j‖*N j)*C*(1+t)^(-(7:ℝ)/6) := by
  obtain ⟨C,Cp,dm⟩ := bare_dm hν
  refine ⟨C,Cp,fun {a P N g} hP hs hg b t ht h => ?_⟩
  have cb := bare_weighted_cont hν t b
  let F : ℕ → SlabWave → ℂ := fun j k => a j*(P j k*(bareWeightedLeg ν t b k*conj (stepWave h k)))
  have hF : ∀ j k,‖F j k‖ ≤ ‖a j‖*N j*(1/ν^2) := fun j k => by
    simp only [F,norm_mul,RCLike.norm_conj,wave_unit205,mul_one]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (frep_bound (hP j) k) ?_ (norm_nonneg _)
      (frep_nonneg (hP j))) (norm_nonneg _)
    rw [← sAmp_leg]; exact sAmp_bound hν b _
  have cF : ∀ j,Continuous (F j) := fun j => continuous_const.mul ((frep_cont (hP j)).mul (cb.mul
    (Complex.continuous_conj.comp (by unfold stepWave; fun_prop))))
  have iF : ∀ j,Integrable (F j) waveLaw := fun j =>
    (cF j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have sF : Summable fun j => ∫ k,‖F j k‖ ∂waveLaw := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_)
      (hs.mul_right (1/ν^2))
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
      (ae_of_all _ (hF j))).trans ?_
    simp
  have ex : localCoefficient (slink ν b g t) 0 h=∑' j,∫ k,F j k ∂waveLaw := by
    rw [integral_tsum_of_summable_integral_norm iF sF]
    unfold localCoefficient slink
    congr 1; funext k
    rw [← (hg k).tsum_eq,sAmp_leg,← tsum_mul_right,← tsum_mul_right]
    congr 1; funext j
    simp only [F]; ring
  rw [ex]
  have hr : 0 ≤ C*(1+t)^(-(7:ℝ)/6) := (norm_nonneg _).trans (dm t ht b 0)
  have bm : ∀ j,‖∫ k,F j k ∂waveLaw‖ ≤ ‖a j‖*N j*(C*(1+t)^(-(7:ℝ)/6)) := fun j => by
    simp only [F,integral_const_mul,norm_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (frep_int hν ht (dm t ht b) (hP j) h) (norm_nonneg _)
  have s2 : Summable fun j => ‖a j‖*N j*(C*(1+t)^(-(7:ℝ)/6)) := hs.mul_right _
  calc ‖∑' j,∫ k,F j k ∂waveLaw‖ ≤ ∑' j,‖∫ k,F j k ∂waveLaw‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bm s2)
    _ ≤ ∑' j,‖a j‖*N j*(C*(1+t)^(-(7:ℝ)/6)) :=
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bm s2).tsum_le_tsum bm s2
    _ = _ := by rw [tsum_mul_right]; ring

theorem legDecay_series {ν : ℝ} (hν : 0<ν) {a : ℕ → ℂ} {P : ℕ → SlabWave → ℂ} {N : ℕ → ℝ} {g : SlabWave → ℂ}
    (hP : ∀ j,FRep (N j) (P j)) (hs : Summable (fun j => ‖a j‖*N j)) (hg : ∀ k,HasSum (fun j => a j*P j k) (g k))
    (b : Bool) : LegDecay ν b g := by
  obtain ⟨C,Cp,h⟩ := series_decay hν
  have h0 : 0 ≤ ∑' j,‖a j‖*N j := tsum_nonneg fun j => mul_nonneg (norm_nonneg _) (frep_nonneg (hP j))
  refine ⟨(∑' j,‖a j‖*N j)*C+1,by positivity,fun t ht k => (h hP hs hg b t ht k).trans ?_⟩
  have : 0 ≤ (1+t)^(-(7:ℝ)/6) := Real.rpow_nonneg (by linarith) _
  nlinarith

theorem legDecay_frep {ν : ℝ} (hν : 0<ν) {N : ℝ} {g : SlabWave → ℂ} (hg : FRep N g) (b : Bool) :
    LegDecay ν b g := by
  refine legDecay_series hν (a:=fun j => if j=0 then 1 else 0) (P:=fun _ => g) (N:=fun _ => N)
    (fun _ => hg) ?_ (fun k => ?_) b
  · refine summable_of_ne_finset_zero (s:={0}) fun j hj => ?_
    have : j ≠ 0 := by simpa using hj
    simp [this]
  · have e : (fun j => (if j=0 then (1:ℂ) else 0)*g k)=fun j => if j=0 then g k else 0 := by
      funext j; split_ifs <;> simp
    show HasSum (fun j => (if j=0 then (1:ℂ) else 0)*g k) (g k)
    rw [e]; exact hasSum_ite_eq 0 _

theorem frep_congr {N : ℝ} {g g' : SlabWave → ℂ} (h : FRep N g) (e : ∀ k,g k=g' k) : FRep N g' := by
  have : g=g' := funext e
  rwa [← this]

/-! ### `Ω` as a binomial series in the trigonometric `w` -/

theorem choose_summable {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) :
    Summable fun j => ‖Ring.choose (1/2:ℝ) j‖*r^j := by
  have h := (binomialSeries ℝ (1/2:ℝ)).summable_norm_mul_pow (r:=⟨r,r0⟩)
    (lt_of_lt_of_le (ENNReal.coe_lt_one_iff.2 (NNReal.coe_lt_coe.1 (by simpa using r1)))
      binomialSeries_radius_ge_one)
  simpa [binomialSeries,FormalMultilinearSeries.ofScalars_norm] using h

theorem sqrt_hasSum {w : ℝ} (hw : |w| < 1) :
    HasSum (fun j => Ring.choose (1/2:ℝ) j*w^j) (Real.sqrt (1+w)) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a:=(1/2:ℝ))).hasSum (y:=w)
    (by rw [EMetric.mem_ball,edist_dist,dist_zero_right,Real.norm_eq_abs]; exact ENNReal.ofReal_lt_one.2 hw)
  rw [Real.sqrt_eq_rpow]
  simpa [binomialSeries,FormalMultilinearSeries.coeff_ofScalars,mul_comm] using h

/-- `\sum_i\cos k_i`. -/
def cw3 (k : SlabWave) : ℝ := (fourier 1 k.1).re+(fourier 1 k.2.1).re+(fourier 1 k.2.2).re

theorem re_four_le (x : WaveCircle) : |(fourier 1 x).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (by simp)

theorem cw3_le (k : SlabWave) : |cw3 k| ≤ 3 := by
  have a := re_four_le k.1; have b := re_four_le k.2.1; have c := re_four_le k.2.2
  unfold cw3; rw [abs_le] at *; constructor <;> linarith

theorem om_eq {ν : ℝ} (k : SlabWave) :
    om ν k=Real.sqrt (ν^2+6)*Real.sqrt (1+(-2*cw3 k/(ν^2+6))) := by
  have m : 0 < ν^2+6 := by positivity
  rw [← Real.sqrt_mul m.le]
  simp only [om,bareFrequency,limitingNormalMass,cw3]
  congr 1; field_simp; ring

theorem re_four_eq (x : WaveCircle) : ((fourier 1 x).re:ℂ)=(fourier 1 x+fourier (-1) x)/2 := by
  rw [fourier_neg,Complex.re_eq_add_conj]

theorem frep_w (ν : ℝ) : FRep (6/(ν^2+6)) (fun k => ((-2*cw3 k/(ν^2+6) : ℝ):ℂ)) := by
  have m : 0 < ν^2+6 := by positivity
  set a : ℂ := -(1/(ν^2+6):ℝ)
  have na : ‖a‖=1/(ν^2+6) := by
    simp only [a,norm_neg,Complex.norm_real,Real.norm_eq_abs]; exact abs_of_pos (by positivity)
  have h := frep_add (frep_add (frep_add (frep_step a (1,0,0)) (frep_step a (-1,0,0)))
    (frep_add (frep_step a (0,1,0)) (frep_step a (0,-1,0))))
    (frep_add (frep_step a (0,0,1)) (frep_step a (0,0,-1)))
  refine frep_mono (frep_congr h fun k => ?_) (le_of_eq (by rw [na]; ring))
  simp only [stepWave,cw3,fourier_zero,mul_one,one_mul,a]
  push_cast
  rw [re_four_eq,re_four_eq,re_four_eq]
  field_simp; ring

theorem frep_wpow (ν : ℝ) (j : ℕ) :
    FRep ((6/(ν^2+6))^j) (fun k => ((-2*cw3 k/(ν^2+6) : ℝ):ℂ)^j) := frep_pow (frep_w ν) j

/-- **`ΩT` for a finite Fourier sum `T` carries the dispersive bound.** -/
theorem legDecay_omT {ν : ℝ} (hν : 0<ν) {N0 : ℝ} {T : SlabWave → ℂ} (hT : FRep N0 T) (b : Bool) :
    LegDecay ν b (fun k => (om ν k:ℂ)*T k) := by
  have m : 0 < ν^2+6 := by positivity
  have r0 : 0 ≤ 6/(ν^2+6) := by positivity
  have r1 : 6/(ν^2+6) < 1 := by rw [div_lt_one m]; nlinarith
  have hN0 := frep_nonneg hT
  refine legDecay_series hν (a:=fun j => ((Real.sqrt (ν^2+6)*Ring.choose (1/2:ℝ) j : ℝ):ℂ))
    (P:=fun j k => ((-2*cw3 k/(ν^2+6) : ℝ):ℂ)^j*T k) (N:=fun j => (6/(ν^2+6))^j*N0)
    (fun j => frep_mul (frep_wpow ν j) hT) ?_ (fun k => ?_) b
  · have := ((choose_summable r0 r1).mul_left (Real.sqrt (ν^2+6))).mul_right N0
    refine this.congr fun j => ?_
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  · have w1 : |-2*cw3 k/(ν^2+6)| < 1 := by
      rw [abs_div,abs_of_pos m,abs_mul,div_lt_one m]
      have := cw3_le k; norm_num; nlinarith
    have h := ((Complex.hasSum_ofReal.2 (sqrt_hasSum w1)).mul_left (Real.sqrt (ν^2+6):ℂ)).mul_right (T k)
    rw [om_eq]; push_cast
    refine h.congr_fun fun j => ?_
    push_cast; ring

theorem w_abs {ν : ℝ} (k : SlabWave) : |-2*cw3 k/(ν^2+6)| ≤ 1 := by
  have m : 0 < ν^2+6 := by positivity
  rw [abs_div,abs_of_pos m,abs_mul,div_le_one m]
  have := cw3_le k; norm_num; nlinarith

theorem om_sq' {ν : ℝ} (k : SlabWave) : om ν k^2=(ν^2+6)*(1+(-2*cw3 k/(ν^2+6))) := by
  have m : 0 < ν^2+6 := by positivity
  have w := abs_le.1 (w_abs (ν:=ν) k)
  rw [om_eq,mul_pow,Real.sq_sqrt m.le,Real.sq_sqrt (by linarith)]

theorem frep_omsq (ν : ℝ) : FRep (ν^2+12) (fun k => ((om ν k^2 : ℝ):ℂ)) := by
  have m : 0 < ν^2+6 := by positivity
  have h := frep_add (frep_const ((ν^2+6:ℝ):ℂ)) (frep_mul (frep_const ((ν^2+6:ℝ):ℂ)) (frep_w ν))
  refine frep_mono (frep_congr h fun k => ?_) (le_of_eq ?_)
  · rw [om_sq']; push_cast; ring
  · simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos m]; field_simp; ring

/-- **The even weight `Ω^2T_E`.** -/
theorem legDecay_even {ν : ℝ} (hν : 0<ν) {T : SlabWave → ℝ} (hT : PWSum T) (b : Bool) :
    LegDecay ν b (rcw fun k => om ν k^2*T k) := by
  obtain ⟨N,hN⟩ := frep_pw hT
  refine legDecay_frep hν (frep_congr (frep_mul (frep_omsq ν) hN) fun k => ?_) b
  simp only [rcw]; push_cast; ring

/-- **The odd weight `-sΩT_O`.** -/
theorem legDecay_odd {ν : ℝ} (hν : 0<ν) {T : SlabWave → ℝ} (hT : PWSum T) (s b : Bool) :
    LegDecay ν b (rcw fun k => -(waveSign s*om ν k*T k)) := by
  obtain ⟨N,hN⟩ := frep_pw hT
  have h := legDecay_omT hν (frep_mul (frep_const (-(waveSign s:ℂ))) hN) b
  have e : (fun k => (om ν k:ℂ)*((fun _ => -(waveSign s:ℂ)) k*(fun k => (T k:ℂ)) k))=
      rcw fun k => -(waveSign s*om ν k*T k) := by
    funext k; simp only [rcw]; push_cast; ring
  rw [e] at h; exact h

/-- **The identity weight.** -/
theorem legDecay_one {ν : ℝ} (hν : 0<ν) (b : Bool) : LegDecay ν b (rcw fun _ => 1) := by
  refine legDecay_frep hν (frep_congr (frep_const 1) fun k => ?_) b
  simp [rcw]

end
end SlabHeat3D.EulerSum
