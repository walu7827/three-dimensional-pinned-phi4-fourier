import SlabHeat3D.M4EvenInversion
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# M4: the frequency isometry of le:dir-face

directional.tex, proof of le:dir-face: "The map `(𝒱y)(ξ)=(2π)^{-1/2}∫_0^∞e^{-itξ}(2D')^{1/2}e^{tC'}y dt`
is an isometry by Plancherel and the real energy". For a generator `A` with
`⟨v,Av⟩≤-σ‖v‖²` (`σ>0`; `A=C'-σ`), put `x_ξ=∫_0^∞cos(ξt)e^{tA}Y`, `y_ξ=∫_0^∞sin(ξt)e^{tA}Y`, so
`x+iy=(-A-iξ)^{-1}Y`. Then `‖𝒱Y(ξ)‖²=(⟨x,2Dx⟩+⟨y,2Dy⟩)/2π` with `2D=-(A+A^*)`, and the isometry is
`∫(⟨x,2Dx⟩+⟨y,2Dy⟩)dξ=2π‖Y‖²`. Proof: the real energy identity gives `⟨x,2Dx⟩+⟨y,2Dy⟩=2⟨Y,x⟩`,
and `∫⟨Y,x_ξ⟩dξ=π‖Y‖²` is Fourier inversion at `0` for `t↦⟨Y,e^{|t|A}Y⟩`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter NormedSpace
open scoped Topology RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The semigroup orbit `t↦e^{tA}Y`. -/
def orbit (A : E →L[ℝ] E) (Y : E) (t : ℝ) : E := (exp (t • A)) Y

theorem orbit_hasDerivAt (A : E →L[ℝ] E) (Y : E) (t : ℝ) :
    HasDerivAt (orbit A Y) (A (orbit A Y t)) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂:=ℝ) A t).clm_apply (hasDerivAt_const t Y)
  simpa [orbit] using h

omit [FiniteDimensional ℝ E] in
theorem orbit_zero (A : E →L[ℝ] E) (Y : E) : orbit A Y 0=Y := by simp [orbit]

/-- **Decay.** `⟨v,Av⟩≤-σ‖v‖²` gives `‖e^{tA}Y‖²≤e^{-2σt}‖Y‖²` for `t≥0`. -/
theorem orbit_decay (A : E →L[ℝ] E) {σ : ℝ} (hA : ∀ v,⟪v,A v⟫ ≤ -σ*‖v‖^2) (Y : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖orbit A Y t‖^2 ≤ Real.exp (-2*σ*t)*‖Y‖^2 := by
  set g : ℝ → ℝ := fun s => Real.exp (2*σ*s)*‖orbit A Y s‖^2
  have hg : ∀ s,HasDerivAt g (Real.exp (2*σ*s)*(2*σ*‖orbit A Y s‖^2+2*⟪orbit A Y s,A (orbit A Y s)⟫)) s := by
    intro s
    have h1 : HasDerivAt (fun s => Real.exp (2*σ*s)) (Real.exp (2*σ*s)*(2*σ)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2*σ)).exp
    have h2 := (orbit_hasDerivAt A Y s).norm_sq
    convert h1.mul h2 using 1
    ring
  have hanti : Antitone g := by
    refine antitone_of_deriv_nonpos (fun s => (hg s).differentiableAt) fun s => ?_
    rw [(hg s).deriv]
    have := hA (orbit A Y s)
    have : 0 ≤ Real.exp (2*σ*s) := (Real.exp_pos _).le
    nlinarith
  have := hanti ht
  simp only [g,mul_zero,Real.exp_zero,one_mul,orbit_zero] at this
  have e : Real.exp (-2*σ*t)*Real.exp (2*σ*t)=1 := by rw [← Real.exp_add]; ring_nf; simp
  calc ‖orbit A Y t‖^2 = Real.exp (-2*σ*t)*(Real.exp (2*σ*t)*‖orbit A Y t‖^2) := by
        rw [← mul_assoc,e,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le

variable (A : E →L[ℝ] E) {σ : ℝ} (hσ : 0<σ) (hA : ∀ v,⟪v,A v⟫ ≤ -σ*‖v‖^2) (Y : E)
include hσ hA

theorem orbit_norm_le {t : ℝ} (ht : 0 ≤ t) : ‖orbit A Y t‖ ≤ Real.exp (-σ*t)*‖Y‖ := by
  have h := orbit_decay A hA Y ht
  have e : Real.exp (-2*σ*t)=(Real.exp (-σ*t))^2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [e,← mul_pow] at h
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (two_ne_zero) |>.mp h

omit hσ hA in
theorem orbit_continuous : Continuous (orbit A Y) :=
  continuous_iff_continuousAt.mpr fun t => (orbit_hasDerivAt A Y t).continuousAt

/-- `t↦c(t)•e^{tA}Y` is integrable on `(0,∞)` for a continuous `|c|≤1`. -/
theorem orbit_smul_integrable {c : ℝ → ℝ} (hc : Continuous c) (hc1 : ∀ t,|c t| ≤ 1) :
    IntegrableOn (fun t => c t • orbit A Y t) (Ioi 0) := by
  have hb : IntegrableOn (fun t => Real.exp (-σ*t)*‖Y‖) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hσ).mul_const _
  refine hb.mono' ((hc.smul (orbit_continuous A Y)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  calc (|c t|)*‖orbit A Y t‖ ≤ 1*(Real.exp (-σ*t)*‖Y‖) :=
        mul_le_mul (hc1 t) (orbit_norm_le A hσ hA Y (le_of_lt ht)) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- `x_ξ=∫_0^∞cos(ξt)e^{tA}Y`. -/
def resX (ξ : ℝ) : E := ∫ t in Ioi 0,Real.cos (ξ*t) • orbit A Y t
/-- `y_ξ=∫_0^∞sin(ξt)e^{tA}Y`. -/
def resY (ξ : ℝ) : E := ∫ t in Ioi 0,Real.sin (ξ*t) • orbit A Y t

theorem orbit_tendsto_zero {c : ℝ → ℝ} (hc1 : ∀ t,|c t| ≤ 1) :
    Tendsto (fun t => c t • orbit A Y t) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t => Real.exp (-σ*t)*‖Y‖) atTop (𝓝 0) := by
    have : Tendsto (fun t => Real.exp (-σ*t)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hσ)
      simpa [Function.comp_def,neg_mul] using this
    simpa using this.mul_const ‖Y‖
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [norm_smul,Real.norm_eq_abs]
  calc (|c t|)*‖orbit A Y t‖ ≤ 1*(Real.exp (-σ*t)*‖Y‖) :=
        mul_le_mul (hc1 t) (orbit_norm_le A hσ hA Y ht) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- **The resolvent equations.** `-Ax_ξ+ξy_ξ=Y` and `-Ay_ξ-ξx_ξ=0`, i.e. `(-A-iξ)(x+iy)=Y`. -/
theorem res_eq (ξ : ℝ) : -A (resX A Y ξ)+ξ • resY A Y ξ=Y ∧ -A (resY A Y ξ)-ξ • resX A Y ξ=0 := by
  have hcos := orbit_smul_integrable A hσ hA Y (c:=fun t => Real.cos (ξ*t)) (by fun_prop)
    (fun t => Real.abs_cos_le_one _)
  have hsin := orbit_smul_integrable A hσ hA Y (c:=fun t => Real.sin (ξ*t)) (by fun_prop)
    (fun t => Real.abs_sin_le_one _)
  have hAc : ∫ t in Ioi 0,A (Real.cos (ξ*t) • orbit A Y t)=A (resX A Y ξ) :=
    ContinuousLinearMap.integral_comp_comm A hcos
  have hAs : ∫ t in Ioi 0,A (Real.sin (ξ*t) • orbit A Y t)=A (resY A Y ξ) :=
    ContinuousLinearMap.integral_comp_comm A hsin
  constructor
  · -- `F=cos(ξt)e^{tA}Y`, `F'=-ξsin•u+cos•Au`
    have hd : ∀ t ∈ Ici (0:ℝ),HasDerivAt (fun t => Real.cos (ξ*t) • orbit A Y t)
        ((-ξ) • (Real.sin (ξ*t) • orbit A Y t)+A (Real.cos (ξ*t) • orbit A Y t)) t := by
      intro t _
      have h1 : HasDerivAt (fun t => Real.cos (ξ*t)) (-Real.sin (ξ*t)*ξ) t := by
        simpa using ((hasDerivAt_id t).const_mul ξ).cos
      convert h1.smul (orbit_hasDerivAt A Y t) using 1
      rw [map_smul]; module
    have i1 : Integrable (fun x => (-ξ) • (Real.sin (ξ*x) • orbit A Y x)) (volume.restrict (Ioi 0)) :=
      hsin.smul (-ξ)
    have i2 : Integrable (fun x => A (Real.cos (ξ*x) • orbit A Y x)) (volume.restrict (Ioi 0)) :=
      ContinuousLinearMap.integrable_comp A hcos
    have hi := integral_Ioi_of_hasDerivAt_of_tendsto' hd (i1.add i2)
      (orbit_tendsto_zero A hσ hA Y (c:=fun t => Real.cos (ξ*t)) (fun t => Real.abs_cos_le_one _))
    rw [integral_add i1 i2,integral_smul,hAc] at hi
    simp only [mul_zero,Real.cos_zero,one_smul,orbit_zero,zero_sub] at hi
    have : resY A Y ξ=∫ t in Ioi 0,Real.sin (ξ*t) • orbit A Y t := rfl
    rw [← this] at hi
    calc -A (resX A Y ξ)+ξ • resY A Y ξ=-((-ξ) • resY A Y ξ+A (resX A Y ξ)) := by module
      _ = Y := by rw [hi]; simp
  · have hd : ∀ t ∈ Ici (0:ℝ),HasDerivAt (fun t => Real.sin (ξ*t) • orbit A Y t)
        (ξ • (Real.cos (ξ*t) • orbit A Y t)+A (Real.sin (ξ*t) • orbit A Y t)) t := by
      intro t _
      have h1 : HasDerivAt (fun t => Real.sin (ξ*t)) (Real.cos (ξ*t)*ξ) t := by
        simpa using ((hasDerivAt_id t).const_mul ξ).sin
      convert h1.smul (orbit_hasDerivAt A Y t) using 1
      rw [map_smul]; module
    have i1 : Integrable (fun x => ξ • (Real.cos (ξ*x) • orbit A Y x)) (volume.restrict (Ioi 0)) :=
      hcos.smul ξ
    have i2 : Integrable (fun x => A (Real.sin (ξ*x) • orbit A Y x)) (volume.restrict (Ioi 0)) :=
      ContinuousLinearMap.integrable_comp A hsin
    have hi := integral_Ioi_of_hasDerivAt_of_tendsto' hd (i1.add i2)
      (orbit_tendsto_zero A hσ hA Y (c:=fun t => Real.sin (ξ*t)) (fun t => Real.abs_sin_le_one _))
    rw [integral_add i1 i2,integral_smul,hAs] at hi
    simp only [mul_zero,Real.sin_zero,zero_smul,sub_zero] at hi
    have : resX A Y ξ=∫ t in Ioi 0,Real.cos (ξ*t) • orbit A Y t := rfl
    rw [← this] at hi
    calc -A (resY A Y ξ)-ξ • resX A Y ξ=-(ξ • resX A Y ξ+A (resY A Y ξ)) := by abel
      _ = 0 := by rw [hi]; simp

/-- **The real energy identity.** `⟨x,2Dx⟩+⟨y,2Dy⟩=2⟨Y,x⟩`, `2D=-(A+A^*)`, written with
`⟨v,2Dv⟩=-2⟨v,Av⟩`. -/
theorem res_energy (ξ : ℝ) :
    -2*⟪resX A Y ξ,A (resX A Y ξ)⟫-2*⟪resY A Y ξ,A (resY A Y ξ)⟫=2*⟪Y,resX A Y ξ⟫ := by
  obtain ⟨h1,h2⟩ := res_eq A hσ hA Y ξ
  generalize resX A Y ξ = x at *
  generalize resY A Y ξ = y at *
  have e1 : A x=ξ • y-Y := by rw [← h1]; abel
  have e2 : A y=-(ξ • x) := by
    have : A y+ξ • x=0 := by rw [← neg_eq_zero,neg_add,← sub_eq_add_neg]; exact h2
    exact eq_neg_of_add_eq_zero_left this
  rw [e1,e2,inner_sub_right,inner_smul_right,inner_neg_right,inner_smul_right,real_inner_comm y,
    real_inner_comm Y]
  ring

/-- `φ(ξ)=⟨Y,x_ξ⟩=-⟨x,Ax⟩-⟨y,Ay⟩`. -/
theorem res_phi (ξ : ℝ) : ⟪Y,resX A Y ξ⟫=-⟪resX A Y ξ,A (resX A Y ξ)⟫-⟪resY A Y ξ,A (resY A Y ξ)⟫ := by
  have := res_energy A hσ hA Y ξ; linarith

theorem res_coercive (ξ : ℝ) :
    σ*(‖resX A Y ξ‖^2+‖resY A Y ξ‖^2) ≤ ⟪Y,resX A Y ξ⟫ := by
  rw [res_phi A hσ hA Y ξ]
  have := hA (resX A Y ξ); have := hA (resY A Y ξ); nlinarith

theorem res_bound (ξ : ℝ) : ‖resX A Y ξ‖^2+‖resY A Y ξ‖^2 ≤ (‖Y‖/σ)^2 := by
  have hc := res_coercive A hσ hA Y ξ
  have hcs : ⟪Y,resX A Y ξ⟫ ≤ ‖Y‖*‖resX A Y ξ‖ := real_inner_le_norm _ _
  set a := ‖resX A Y ξ‖; set b := ‖resY A Y ξ‖
  have ha : 0 ≤ a := norm_nonneg _; have hb : 0 ≤ b := norm_nonneg _
  have hY : 0 ≤ ‖Y‖ := norm_nonneg _
  have : σ*(a^2+b^2) ≤ ‖Y‖*Real.sqrt (a^2+b^2) := by
    refine hc.trans (hcs.trans (mul_le_mul_of_nonneg_left ?_ hY))
    calc a=|a| := (abs_of_nonneg ha).symm
      _ ≤ _ := Real.abs_le_sqrt (by nlinarith)
  set r := Real.sqrt (a^2+b^2)
  have hr : r^2=a^2+b^2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  rw [← hr] at this ⊢
  rw [div_pow,le_div_iff₀ (by positivity)]
  have : σ*r ≤ ‖Y‖ := by
    rcases hr0.lt_or_eq with h | h
    · nlinarith
    · rw [← h]; simp
  nlinarith

theorem res_phi_nonneg (ξ : ℝ) : 0 ≤ ⟪Y,resX A Y ξ⟫ :=
  (mul_nonneg hσ.le (by positivity)).trans (res_coercive A hσ hA Y ξ)

/-- **Decay in `ξ`.** `(1+ξ²)φ(ξ)≤‖Y‖²/σ+2‖A‖(‖Y‖+‖A‖‖Y‖/σ)²`. -/
theorem res_phi_decay (ξ : ℝ) :
    (1+ξ^2)*⟪Y,resX A Y ξ⟫ ≤ ‖Y‖^2/σ+2*‖A‖*(‖Y‖+‖A‖*(‖Y‖/σ))^2 := by
  obtain ⟨h1,h2⟩ := res_eq A hσ hA Y ξ
  have hb := res_bound A hσ hA Y ξ
  have hφ := res_phi A hσ hA Y ξ
  have hc := res_coercive A hσ hA Y ξ
  generalize resX A Y ξ = x at *
  generalize resY A Y ξ = y at *
  have hx : ‖x‖ ≤ ‖Y‖/σ := by
    have : ‖x‖^2 ≤ (‖Y‖/σ)^2 := by nlinarith [sq_nonneg ‖y‖]
    exact pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.mp this
  have hy : ‖y‖ ≤ ‖Y‖/σ := by
    have : ‖y‖^2 ≤ (‖Y‖/σ)^2 := by nlinarith [sq_nonneg ‖x‖]
    exact pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.mp this
  set c := ‖Y‖+‖A‖*(‖Y‖/σ)
  have hA0 : 0 ≤ ‖A‖ := norm_nonneg _
  -- `|ξ|‖x‖=‖Ay‖`, `|ξ|‖y‖=‖Y+Ax‖`
  have hξx : (|ξ|)*‖x‖ ≤ c := by
    have e : ξ • x=-A y := by
      have : A y+ξ • x=0 := by rw [← neg_eq_zero,neg_add,← sub_eq_add_neg]; exact h2
      rw [eq_neg_of_add_eq_zero_left this]; simp
    have : ‖ξ • x‖=(|ξ|)*‖x‖ := by rw [norm_smul,Real.norm_eq_abs]
    rw [← this,e,norm_neg]
    calc ‖A y‖ ≤ ‖A‖*‖y‖ := A.le_opNorm y
      _ ≤ ‖A‖*(‖Y‖/σ) := mul_le_mul_of_nonneg_left hy hA0
      _ ≤ c := le_add_of_nonneg_left (norm_nonneg _)
  have hξy : (|ξ|)*‖y‖ ≤ c := by
    have e : ξ • y=Y+A x := by rw [← h1]; abel
    have : ‖ξ • y‖=(|ξ|)*‖y‖ := by rw [norm_smul,Real.norm_eq_abs]
    rw [← this,e]
    calc ‖Y+A x‖ ≤ ‖Y‖+‖A x‖ := norm_add_le _ _
      _ ≤ ‖Y‖+‖A‖*‖x‖ := add_le_add le_rfl (A.le_opNorm x)
      _ ≤ c := add_le_add le_rfl (mul_le_mul_of_nonneg_left hx hA0)
  have hax : (|⟪x,A x⟫|) ≤ ‖A‖*‖x‖^2 := by
    calc (|⟪x,A x⟫|) ≤ ‖x‖*‖A x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖*(‖A‖*‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)
      _ = _ := by ring
  have hay : (|⟪y,A y⟫|) ≤ ‖A‖*‖y‖^2 := by
    calc (|⟪y,A y⟫|) ≤ ‖y‖*‖A y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖y‖*(‖A‖*‖y‖) := mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg _)
      _ = _ := by ring
  have hφ1 : ⟪Y,x⟫ ≤ ‖A‖*(‖x‖^2+‖y‖^2) := by
    rw [hφ]; have := neg_abs_le ⟪x,A x⟫; have := neg_abs_le ⟪y,A y⟫; nlinarith
  have hφ0 : ⟪Y,x⟫ ≤ ‖Y‖^2/σ := by
    have : ⟪Y,x⟫ ≤ ‖Y‖*‖x‖ := real_inner_le_norm _ _
    calc ⟪Y,x⟫ ≤ ‖Y‖*‖x‖ := this
      _ ≤ ‖Y‖*(‖Y‖/σ) := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = _ := by ring
  have hsq : ξ^2*(‖x‖^2+‖y‖^2) ≤ 2*c^2 := by
    have e1 : ξ^2*‖x‖^2=((|ξ|)*‖x‖)^2 := by rw [mul_pow,sq_abs]
    have e2 : ξ^2*‖y‖^2=((|ξ|)*‖y‖)^2 := by rw [mul_pow,sq_abs]
    have p1 : ((|ξ|)*‖x‖)^2 ≤ c^2 := pow_le_pow_left₀ (by positivity) hξx 2
    have p2 : ((|ξ|)*‖y‖)^2 ≤ c^2 := pow_le_pow_left₀ (by positivity) hξy 2
    nlinarith
  have : ξ^2*⟪Y,x⟫ ≤ ‖A‖*(2*c^2) := by
    calc ξ^2*⟪Y,x⟫ ≤ ξ^2*(‖A‖*(‖x‖^2+‖y‖^2)) := mul_le_mul_of_nonneg_left hφ1 (sq_nonneg _)
      _ = ‖A‖*(ξ^2*(‖x‖^2+‖y‖^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq hA0
  nlinarith

theorem phi_eq (ξ : ℝ) : ⟪Y,resX A Y ξ⟫=∫ t in Ioi 0,Real.cos (ξ*t)*⟪Y,orbit A Y t⟫ := by
  have hcos := orbit_smul_integrable A hσ hA Y (c:=fun t => Real.cos (ξ*t)) (by fun_prop)
    (fun t => Real.abs_cos_le_one _)
  have := (innerSL ℝ Y).integral_comp_comm hcos
  simp only [innerSL_apply_apply,inner_smul_right] at this
  rw [resX,← this]

theorem phi_continuous : Continuous fun ξ => ⟪Y,resX A Y ξ⟫ := by
  have e : (fun ξ => ⟪Y,resX A Y ξ⟫)=fun ξ => ∫ t in Ioi 0,Real.cos (ξ*t)*⟪Y,orbit A Y t⟫ :=
    funext (phi_eq A hσ hA Y)
  rw [e]
  have hb : IntegrableOn (fun t => Real.exp (-σ*t)*‖Y‖*‖Y‖) (Ioi 0) :=
    ((exp_neg_integrableOn_Ioi 0 hσ).mul_const _).mul_const _
  have hhc : Continuous fun t => ⟪Y,orbit A Y t⟫ := continuous_const.inner (orbit_continuous A Y)
  refine continuous_of_dominated (fun ξ => (by fun_prop : Continuous fun t => Real.cos (ξ*t)).mul hhc
    |>.aestronglyMeasurable) (fun ξ => ?_) hb (Eventually.of_forall fun t => by fun_prop)
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  calc (|Real.cos (ξ*t)|)*|⟪Y,orbit A Y t⟫| ≤ 1*(‖Y‖*‖orbit A Y t‖) :=
        mul_le_mul (Real.abs_cos_le_one _) (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
    _ ≤ _ := by
        rw [one_mul,mul_comm (Real.exp _ * _)]
        have := orbit_norm_le A hσ hA Y (le_of_lt ht)
        nlinarith [norm_nonneg Y]

theorem phi_integrable : Integrable fun ξ => ⟪Y,resX A Y ξ⟫ := by
  set K := ‖Y‖^2/σ+2*‖A‖*(‖Y‖+‖A‖*(‖Y‖/σ))^2
  refine (integrable_inv_one_add_sq.const_mul K).mono' (phi_continuous A hσ hA Y).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (res_phi_nonneg A hσ hA Y ξ),← div_eq_mul_inv,le_div_iff₀ (by positivity),
    mul_comm]
  exact res_phi_decay A hσ hA Y ξ

/-- **The frequency isometry.** `∫_ℝ(⟨x_ξ,2Dx_ξ⟩+⟨y_ξ,2Dy_ξ⟩)dξ=2π‖Y‖²`, `⟨v,2Dv⟩=-2⟨v,Av⟩`. -/
theorem freq_isometry :
    Integrable (fun ξ => -2*⟪resX A Y ξ,A (resX A Y ξ)⟫-2*⟪resY A Y ξ,A (resY A Y ξ)⟫) ∧
    ∫ ξ,(-2*⟪resX A Y ξ,A (resX A Y ξ)⟫-2*⟪resY A Y ξ,A (resY A Y ξ)⟫)=2*Real.pi*‖Y‖^2 := by
  have e : (fun ξ => -2*⟪resX A Y ξ,A (resX A Y ξ)⟫-2*⟪resY A Y ξ,A (resY A Y ξ)⟫)=
      fun ξ => 2*⟪Y,resX A Y ξ⟫ := funext (res_energy A hσ hA Y)
  rw [e]
  refine ⟨(phi_integrable A hσ hA Y).const_mul 2,?_⟩
  rw [integral_const_mul]
  have hφ := phi_integrable A hσ hA Y
  have e2 : (fun ξ => ⟪Y,resX A Y ξ⟫)=fun ξ => ∫ t in Ioi 0,Real.cos (ξ*t)*⟪Y,orbit A Y t⟫ :=
    funext (phi_eq A hσ hA Y)
  rw [e2] at hφ ⊢
  have hhc : Continuous fun t => ⟪Y,orbit A Y t⟫ := continuous_const.inner (orbit_continuous A Y)
  rw [even_inversion hhc (K:=‖Y‖*‖Y‖) hσ (fun t ht => ?_) hφ]
  · simp [orbit_zero,real_inner_self_eq_norm_sq]; ring
  · calc (|⟪Y,orbit A Y t⟫|) ≤ ‖Y‖*‖orbit A Y t‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Y‖*(Real.exp (-σ*t)*‖Y‖) := mul_le_mul_of_nonneg_left (orbit_norm_le A hσ hA Y ht) (norm_nonneg _)
      _ = _ := by ring

end
end SlabHeat3D
