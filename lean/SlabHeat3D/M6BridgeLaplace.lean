import Mathlib

/-! # M6: deterministic Laplace identities for the positive-width bridge

Two real-variable identities used for the resolvent `R_λ=∫_0^∞e^{-λr}U_r dr`
in the proof of (bridge):

* `laplace_primitive`: `∫_0^∞e^{-μT}∫_0^Th = μ⁻¹∫_0^∞e^{-μT}h(T)dT` for a
  continuous `h` of exponential type `κ<μ`. With the integrated generator
  identity this gives `R_λ𝒦p=p-λR_λp` on the polynomial trial.
* `laplace_lag_double`: `∫_0^∞∫_0^∞e^{-λ(r+s)}c(|r-s|)=λ⁻¹∫_0^∞e^{-λu}c(u)du`.
  It computes `‖∫_0^∞e^{-λr}b(X_r)dr‖²` from the stationary lag correlation.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter Real
open scoped Topology Interval

noncomputable section

theorem m6_exp_integrableOn {a : ℝ} (ha : 0<a) (c : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-a*x)) (Ioi c) :=
  integrableOn_exp_mul_Ioi (by linarith) c

theorem m6_integral_exp_Ioi_zero {a : ℝ} (ha : 0<a) :
    (∫ x in Ioi (0:ℝ), Real.exp (-a*x))=1/a := by
  rw [integral_exp_mul_Ioi (by linarith) 0]; simp

/-- `T e^{-aT}≤(2/a)e^{-(a/2)T}` for `T≥0`. -/
theorem m6_lin_exp_bound {a T : ℝ} (ha : 0<a) :
    T*Real.exp (-a*T)≤2/a*Real.exp (-(a/2)*T) := by
  have h1 : a/2*T+1≤Real.exp (a/2*T) := Real.add_one_le_exp _
  have h2 : T≤2/a*Real.exp (a/2*T) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; nlinarith
  have hp : 0<Real.exp (-(a/2)*T) := Real.exp_pos _
  calc T*Real.exp (-a*T)=T*Real.exp (-(a/2)*T)*Real.exp (-(a/2)*T) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 2/a*Real.exp (a/2*T)*Real.exp (-(a/2)*T)*Real.exp (-(a/2)*T) := by gcongr
    _ = 2/a*Real.exp (-(a/2)*T) := by
        rw [mul_assoc (2/a), ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2; ring

theorem m6_tendsto_exp_neg {a : ℝ} (ha : 0<a) :
    Tendsto (fun T : ℝ => Real.exp (-a*T)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
  refine h.congr fun T => ?_
  simp [Function.comp, neg_mul]

/-- The primitive of an exponential-type function obeys the exponential bound. -/
theorem m6_primitive_bound {h : ℝ → ℝ} {C κ : ℝ} (hκ : 0≤κ)
    (hb : ∀ T, 0≤T → |h T|≤C*Real.exp (κ*T)) {T : ℝ} (hT : 0≤T) :
    |∫ u in (0:ℝ)..T, h u|≤C*T*Real.exp (κ*T) := by
  have k : ∀ u ∈ Ι (0:ℝ) T, ‖h u‖≤C*Real.exp (κ*T) := by
    intro u hu
    rw [uIoc_of_le hT] at hu
    rw [Real.norm_eq_abs]
    refine (hb u hu.1.le).trans ?_
    have hC : 0≤C := by
      have := hb 0 le_rfl; simp at this; exact (abs_nonneg _).trans this
    gcongr; exact hu.2
  have := intervalIntegral.norm_integral_le_of_norm_le_const k
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] at this
  linarith [this, show C*Real.exp (κ*T)*T=C*T*Real.exp (κ*T) by ring]

/-- The primitive bound turned into a decaying Laplace weight. -/
theorem m6_primitive_weight {h : ℝ → ℝ} {C κ μ : ℝ} (hκ : 0≤κ) (hμ : κ<μ)
    (hb : ∀ T, 0≤T → |h T|≤C*Real.exp (κ*T)) {T : ℝ} (hT : 0≤T) :
    |(∫ u in (0:ℝ)..T, h u)*Real.exp (-μ*T)|≤C*(2/(μ-κ))*Real.exp (-((μ-κ)/2)*T) := by
  have ha : 0<μ-κ := by linarith
  have hC : 0≤C := by
    have := hb 0 le_rfl; simp at this; exact (abs_nonneg _).trans this
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := m6_primitive_bound hκ hb hT
  have e : Real.exp (κ*T)*Real.exp (-μ*T)=Real.exp (-(μ-κ)*T) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |∫ u in (0:ℝ)..T, h u| *Real.exp (-μ*T)≤C*T*Real.exp (κ*T)*Real.exp (-μ*T) := by gcongr
    _ = C*(T*Real.exp (-(μ-κ)*T)) := by rw [mul_assoc, e]; ring
    _ ≤ C*(2/(μ-κ)*Real.exp (-((μ-κ)/2)*T)) := mul_le_mul_of_nonneg_left (m6_lin_exp_bound ha) hC
    _ = _ := by ring

theorem m6_primitive_weight_integrable {h : ℝ → ℝ} (hc : Continuous h) {C κ μ : ℝ} (hκ : 0≤κ)
    (hμ : κ<μ) (hb : ∀ T, 0≤T → |h T|≤C*Real.exp (κ*T)) :
    IntegrableOn (fun T => (∫ u in (0:ℝ)..T, h u)*Real.exp (-μ*T)) (Ioi 0) := by
  have ha : 0<(μ-κ)/2 := by linarith
  have Hc : Continuous (fun T : ℝ => ∫ u in (0:ℝ)..T, h u) :=
    intervalIntegral.continuous_primitive (fun _ _ => hc.intervalIntegrable _ _) 0
  refine Integrable.mono' ((m6_exp_integrableOn ha 0).const_mul (C*(2/(μ-κ))))
    ((Hc.mul (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
  rw [Real.norm_eq_abs]; exact m6_primitive_weight hκ hμ hb (le_of_lt hT)

/-- **Laplace transform of a primitive.** For continuous `h` of exponential
type `κ<μ`, `∫_0^∞e^{-μT}∫_0^T h=μ⁻¹∫_0^∞e^{-μT}h`. -/
theorem laplace_primitive {h : ℝ → ℝ} (hc : Continuous h) {C κ μ : ℝ} (hκ : 0≤κ) (hμ : κ<μ)
    (hb : ∀ T, 0≤T → |h T|≤C*Real.exp (κ*T)) :
    (∫ T in Ioi (0:ℝ), Real.exp (-μ*T)*∫ u in (0:ℝ)..T, h u)=
      1/μ*∫ T in Ioi (0:ℝ), Real.exp (-μ*T)*h T := by
  have hμ0 : 0<μ := lt_of_le_of_lt hκ hμ
  have ha : 0<μ-κ := by linarith
  have hC : 0≤C := by
    have := hb 0 le_rfl; simp at this; exact (abs_nonneg _).trans this
  let H := fun T : ℝ => ∫ u in (0:ℝ)..T, h u
  have Hc : Continuous H := intervalIntegral.continuous_primitive (fun _ _ => hc.intervalIntegrable _ _) 0
  let v := fun T : ℝ => -Real.exp (-μ*T)/μ
  have hv : ∀ x, HasDerivAt v (Real.exp (-μ*x)) x := by
    intro x
    have := (((hasDerivAt_id x).const_mul (-μ)).exp.neg).div_const μ
    convert this using 1
    simp; field_simp
  have hH : ∀ x, HasDerivAt H (h x) x := fun x => (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have i1 : IntegrableOn (fun T => H T*Real.exp (-μ*T)) (Ioi 0) :=
    m6_primitive_weight_integrable hc hκ hμ hb
  have i2 : IntegrableOn (fun T => h T*v T) (Ioi 0) := by
    refine Integrable.mono' ((m6_exp_integrableOn ha 0).const_mul (C/μ))
      ((hc.mul (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    rw [Real.norm_eq_abs, abs_mul]
    have e : Real.exp (κ*T)*Real.exp (-μ*T)=Real.exp (-(μ-κ)*T) := by
      rw [← Real.exp_add]; congr 1; ring
    have hv' : |v T|=Real.exp (-μ*T)/μ := by
      simp only [v, neg_div, abs_neg, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hμ0]
    rw [hv']
    calc |h T| *(Real.exp (-μ*T)/μ)≤C*Real.exp (κ*T)*(Real.exp (-μ*T)/μ) := by
          gcongr; exact hb T (le_of_lt hT)
      _ = C/μ*Real.exp (-(μ-κ)*T) := by rw [← e]; ring
  have z0 : Tendsto (fun T => H T*v T) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun T => H T*v T) := Hc.mul (by fun_prop)
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    simpa [H] using this
  have zinf : Tendsto (fun T => H T*v T) atTop (𝓝 0) := by
    have hlim : Tendsto (fun T : ℝ => C*(2/(μ-κ))/μ*Real.exp (-((μ-κ)/2)*T)) atTop (𝓝 0) := by
      simpa using (m6_tendsto_exp_neg (by linarith : 0<(μ-κ)/2)).const_mul (C*(2/(μ-κ))/μ)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [Real.norm_eq_abs]
    have e : H T*v T=-(H T*Real.exp (-μ*T))/μ := by simp only [v]; ring
    rw [e, abs_div, abs_neg, abs_of_pos hμ0, div_le_iff₀ hμ0]
    calc |H T*Real.exp (-μ*T)|≤C*(2/(μ-κ))*Real.exp (-((μ-κ)/2)*T) :=
          m6_primitive_weight hκ hμ hb hT
      _ = C*(2/(μ-κ))/μ*Real.exp (-((μ-κ)/2)*T)*μ := by field_simp
  have ibp := integral_Ioi_mul_deriv_eq_deriv_mul (a:=0) (u:=H) (u':=h) (v:=v)
    (v':=fun T => Real.exp (-μ*T)) (fun x _ => hH x) (fun x _ => hv x) i1 i2 z0 zinf
  have lhs : (∫ T in Ioi (0:ℝ), Real.exp (-μ*T)*∫ u in (0:ℝ)..T, h u)=
      ∫ T in Ioi (0:ℝ), H T*Real.exp (-μ*T) := by
    congr 1; funext T; simp only [H]; ring
  rw [lhs, ibp]
  have rhs : (∫ T in Ioi (0:ℝ), h T*v T)=-(1/μ)*∫ T in Ioi (0:ℝ), Real.exp (-μ*T)*h T := by
    rw [← integral_const_mul]; congr 1; funext T; simp only [v]; ring
  rw [rhs]; ring

/-- Translation of an integral over `(r,∞)` to `(0,∞)`. -/
theorem m6_integral_Ioi_shift (φ : ℝ → ℝ) (r : ℝ) :
    (∫ s in Ioi r, φ s)=∫ u in Ioi (0:ℝ), φ (u+r) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  rw [← integral_add_right_eq_self (μ:=volume) (fun s => (Ioi r).indicator φ s) r]
  congr 1; funext u
  by_cases hu : 0<u
  · have : r<u+r := by linarith
    simp [indicator, hu, this]
  · have : ¬ r<u+r := by linarith
    simp [indicator, hu, this]

/-- **Lag double Laplace identity.**
`∫_0^∞∫_0^∞e^{-λ(r+s)}c(|r-s|)ds dr=λ⁻¹∫_0^∞e^{-λu}c(u)du`. -/
theorem laplace_lag_double {c : ℝ → ℝ} (hc : Continuous c) {C : ℝ} (hC : ∀ u, |c u|≤C)
    {w : ℝ} (hw : 0<w) :
    (∫ r in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), Real.exp (-w*(r+s))*c |r-s|)=
      1/w*∫ u in Ioi (0:ℝ), Real.exp (-w*u)*c u := by
  set L := ∫ u in Ioi (0:ℝ), Real.exp (-w*u)*c u
  have hC0 : 0≤C := (abs_nonneg _).trans (hC 0)
  let h := fun u : ℝ => Real.exp (w*u)*c u
  have hcont : Continuous h := by fun_prop
  have hb : ∀ T, 0≤T → |h T|≤C*Real.exp (w*T) := by
    intro T _
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
    gcongr; exact hC T
  let Φ := fun r : ℝ => ∫ u in (0:ℝ)..r, h u
  have inner : ∀ r, 0<r → (∫ s in Ioi (0:ℝ), Real.exp (-w*(r+s))*c |r-s|)=
      Φ r*Real.exp (-(2*w)*r)+L*Real.exp (-(2*w)*r) := by
    intro r hr
    let F := fun s : ℝ => Real.exp (-w*(r+s))*c |r-s|
    have hF : Continuous F := by fun_prop
    have iF : IntegrableOn F (Ioi 0) := by
      refine Integrable.mono' ((m6_exp_integrableOn hw 0).const_mul C) hF.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hs.out])) (hC _) (abs_nonneg _)
        (Real.exp_pos _).le
    change (∫ s in Ioi (0:ℝ), F s)=_
    rw [← Ioc_union_Ioi_eq_Ioi hr.le, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (iF.mono_set Ioc_subset_Ioi_self) (iF.mono_set (Ioi_subset_Ioi hr.le))]
    congr 1
    · rw [← intervalIntegral.integral_of_le hr.le]
      have e1 : (∫ s in (0:ℝ)..r, F s)=∫ s in (0:ℝ)..r,
          (fun y => h y*Real.exp (-(2*w)*r)) (r-s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hr.le] at hs
        simp only [F, h]
        rw [abs_of_nonneg (by linarith [hs.2] : (0:ℝ)≤r-s),
          show Real.exp (-w*(r+s))=Real.exp (w*(r-s))*Real.exp (-(2*w)*r) by
            rw [← Real.exp_add]; congr 1; ring]
        ring
      rw [e1, intervalIntegral.integral_comp_sub_left (fun y => h y*Real.exp (-(2*w)*r)) r]
      simp only [sub_self, sub_zero]
      rw [intervalIntegral.integral_mul_const]
    · rw [m6_integral_Ioi_shift F r, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      simp only [F]
      rw [show r-(u+r)=-u by ring, abs_neg, abs_of_pos (show (0:ℝ)<u from hu),
        show Real.exp (-w*(r+(u+r)))=Real.exp (-w*u)*Real.exp (-(2*w)*r) by
          rw [← Real.exp_add]; congr 1; ring]
      ring
  have i1 : IntegrableOn (fun r => Φ r*Real.exp (-(2*w)*r)) (Ioi 0) :=
    m6_primitive_weight_integrable hcont (le_of_lt hw) (by linarith) hb
  have i2 : IntegrableOn (fun r => L*Real.exp (-(2*w)*r)) (Ioi 0) :=
    (m6_exp_integrableOn (by linarith : (0:ℝ)<2*w) 0).const_mul L
  rw [setIntegral_congr_fun measurableSet_Ioi inner, integral_add i1 i2]
  have p1 := laplace_primitive hcont (le_of_lt hw) (by linarith : w<2*w) hb
  have e1 : (∫ r in Ioi (0:ℝ), Φ r*Real.exp (-(2*w)*r))=1/(2*w)*L := by
    rw [show (∫ r in Ioi (0:ℝ), Φ r*Real.exp (-(2*w)*r))=
        ∫ r in Ioi (0:ℝ), Real.exp (-(2*w)*r)*∫ u in (0:ℝ)..r, h u by
      congr 1; funext r; simp only [Φ]; ring, p1]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [h]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have e2 : (∫ r in Ioi (0:ℝ), L*Real.exp (-(2*w)*r))=1/(2*w)*L := by
    rw [integral_const_mul, m6_integral_exp_Ioi_zero (by linarith)]; ring
  rw [e1, e2]; ring

end
end SlabHeat3D
