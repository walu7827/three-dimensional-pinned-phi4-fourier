import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# M4: three one-dimensional steps of growing.tex and technical.tex

* `avg_identity` — proof of le:gr-weak:
  > `x_i=h^{-1}∫_0^hV^{(I)}(t)x_i dt-∫_0^h(1-t/h)V^{(I)}(t)𝖡^{(I)}x_i dt`.
  Stated for `V(t)=e^{t𝖡}` on a Banach space.
* `gronwall_affine` — proof of le:gr-sum:
  > Hence `Y'≤C(1+(m+1)Y)`, which gives the first bound
  > `sup_{r≤B_*}Y(r)≤e^{C(1+B_*)(m+1)}`.
  With `Y(0)=0`: `Y(r)≤(a/b)(e^{br}-1)`.
* `interval_decay` — technical.tex, the product energy:
  > `E(r)≤qE(r-T_0)+C∫χ²+η_n`, `q<1`, `r≥T_0`. After the forcing stops
  > there are `⌊B_*/(2T_0)⌋` intervals free of forcing.
  On successive intervals `e_{k+1}≤qe_k+c` gives `e_k≤q^ke_0+c/(1-q)`.
-/

namespace SlabHeat3D.FiniteMin
open intervalIntegral Set

section avg
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **The averaging identity of le:gr-weak.** -/
theorem avg_identity (Bg : V →L[ℝ] V) {h : ℝ} (hh : 0<h) (x : V) :
    x=h⁻¹ • (∫ t in (0)..h,NormedSpace.exp (t • Bg) x)-
      ∫ t in (0)..h,(1-t/h) • NormedSpace.exp (t • Bg) (Bg x) := by
  have hE : ∀ t,HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Bg)) (NormedSpace.exp (t • Bg) * Bg) t :=
    fun t => hasDerivAt_exp_smul_const (𝕂:=ℝ) Bg t
  have hEx : ∀ t,HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Bg) x) (NormedSpace.exp (t • Bg) (Bg x)) t :=
    fun t => (ContinuousLinearMap.apply ℝ V x).hasFDerivAt.comp_hasDerivAt t (hE t)
  have cE : Continuous fun t : ℝ => NormedSpace.exp (t • Bg) :=
    continuous_iff_continuousAt.mpr fun t => (hE t).continuousAt
  have c1 : Continuous fun t : ℝ => NormedSpace.exp (t • Bg) x :=
    (ContinuousLinearMap.apply ℝ V x).continuous.comp cE
  have c2 : Continuous fun t : ℝ => NormedSpace.exp (t • Bg) (Bg x) :=
    (ContinuousLinearMap.apply ℝ V (Bg x)).continuous.comp cE
  have hf : ∀ t,HasDerivAt (fun t => (1-t/h) • NormedSpace.exp (t • Bg) x)
      ((-(1/h)) • NormedSpace.exp (t • Bg) x+(1-t/h) • NormedSpace.exp (t • Bg) (Bg x)) t := by
    intro t
    have hl : HasDerivAt (fun t : ℝ => 1-t/h) (-(1/h)) t := by
      simpa using ((hasDerivAt_id t).div_const h).const_sub 1
    convert hl.smul (hEx t) using 1
    abel
  have cf : Continuous fun t => (-(1/h)) • NormedSpace.exp (t • Bg) x+(1-t/h) • NormedSpace.exp (t • Bg) (Bg x) :=
    (continuous_const.smul c1).add ((continuous_const.sub (continuous_id.div_const h)).smul c2)
  have ftc := integral_eq_sub_of_hasDerivAt (fun t _ => hf t) (cf.intervalIntegrable 0 h)
  have r1 : (1-h/h) • NormedSpace.exp (h • Bg) x-(1-0/h) • NormedSpace.exp ((0:ℝ) • Bg) x=-x := by
    simp [div_self hh.ne']
  rw [r1,intervalIntegral.integral_add (f:=fun t => (-(1/h)) • NormedSpace.exp (t • Bg) x)
      (g:=fun t => (1-t/h) • NormedSpace.exp (t • Bg) (Bg x))
      ((continuous_const.smul c1).intervalIntegrable _ _)
      (((continuous_const.sub (continuous_id.div_const h)).smul c2).intervalIntegrable _ _),
    intervalIntegral.integral_smul] at ftc
  linear_combination (norm := module) ftc

end avg

/-- **Gronwall for `Y'≤a+bY`, `Y(0)=0`, `b>0`:** `Y(r)≤(a/b)(e^{br}-1)` on `[0,B]`. -/
theorem gronwall_affine (Y Y' : ℝ → ℝ) {a b B : ℝ} (hb : 0<b) (hY : ∀ r,HasDerivAt Y (Y' r) r)
    (hY0 : Y 0=0) (hineq : ∀ r ∈ Icc 0 B,Y' r ≤ a+b*Y r) :
    ∀ r ∈ Icc 0 B,Y r ≤ a/b*(Real.exp (b*r)-1) := by
  let g : ℝ → ℝ := fun r => Real.exp (-(b*r))*(Y r+a/b)
  have hg : ∀ r,HasDerivAt g (Real.exp (-(b*r))*(Y' r-b*(Y r+a/b))) r := by
    intro r
    have h0 : HasDerivAt (fun r => -(b*r)) (-b) r := by
      simpa using ((hasDerivAt_id r).const_mul b).neg
    convert (h0.exp).mul ((hY r).add_const (a/b)) using 1; ring
  have anti : AntitoneOn g (Icc 0 B) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 B)
      (continuous_iff_continuousAt.mpr fun r => (hg r).continuousAt).continuousOn
      (fun r _ => (hg r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Icc] at hr
    rw [(hg r).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have := hineq r (Ioo_subset_Icc_self hr)
    have e : b*(Y r+a/b)=b*Y r+a := by field_simp
    linarith
  intro r hr
  have h := anti ⟨le_refl 0,hr.1.trans hr.2⟩ hr hr.1
  simp only [g,mul_zero,neg_zero,Real.exp_zero,one_mul,hY0,zero_add] at h
  have ep : 0<Real.exp (-(b*r)) := Real.exp_pos _
  have e2 : Real.exp (b*r)*Real.exp (-(b*r))=1 := by rw [← Real.exp_add]; simp
  have h2 : Y r+a/b ≤ Real.exp (b*r)*(a/b) := by
    calc Y r+a/b=Real.exp (b*r)*(Real.exp (-(b*r))*(Y r+a/b)) := by rw [← mul_assoc,e2,one_mul]
      _ ≤ Real.exp (b*r)*(a/b) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  nlinarith

/-- **Decay over intervals free of forcing:** `e_{k+1}≤qe_k+c`, `0≤q<1`, gives
`e_k≤q^ke_0+c/(1-q)`. -/
theorem interval_decay (e : ℕ → ℝ) {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q<1) (hc : 0 ≤ c)
    (he : ∀ k,e (k+1) ≤ q*e k+c) : ∀ k,e k ≤ q^k*e 0+c/(1-q) := by
  have h1 : 0<1-q := by linarith
  intro k
  induction k with
  | zero => simp; positivity
  | succ k ih =>
    have := he k
    have e1 : q*(c/(1-q))+c=c/(1-q) := by field_simp; ring
    calc e (k+1) ≤ q*e k+c := this
      _ ≤ q*(q^k*e 0+c/(1-q))+c := by nlinarith
      _ = q^(k+1)*e 0+c/(1-q) := by rw [pow_succ]; linarith [e1]

end SlabHeat3D.FiniteMin
