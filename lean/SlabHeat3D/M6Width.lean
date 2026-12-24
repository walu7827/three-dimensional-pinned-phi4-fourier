import SlabHeat3D.M6Bridge
import SlabHeat3D.Crossing233

/-! # M6: positive widths, R25 (234)–(235), and the identification of the intercept

* (234) `width_admittance_record`: `G_n(z)=∫_0^∞ye^{-y}V_{y/z}dy
  =½-D⁻¹∫_0^∞e^{-zs}C(s)ds`, for the physical admittance `widthAdmittance`
  of `M6Bridge` and the finite-record response `V_T=J_T` of M0.
* (235) `width_kinetic_limit`: for every sequence `α_n→α>0`,
  `G_n(α_nε²)→G^{kin}_ℓ(α)=∫_0^∞ye^{-y}J̄₁(y/α)dy`, where `J̄₁` is the
  crossing response of M5 (`crossingBath`, R25 (233)). The two discarded ends
  are controlled by `ye^{-y}/2`, through dominated convergence.
* `intercept_kinetic_identification`: with (bridge),
  `|𝒢-G^{kin}_ℓ(α)|≤C²αℓ+C√(αℓ)|½-𝒢|^{1/2}` for every `α>0`, hence
  `G^{kin}_ℓ(α)→𝒢` as `α↓0`. No microscopic estimate at zero width is used.
-/

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology Interval
noncomputable section

/-! ## Deterministic Laplace identities -/

theorem m6_lin_le_exp {κ T : ℝ} (hκ : 0<κ) : T≤1/κ*Real.exp (κ*T) := by
  have := Real.add_one_le_exp (κ*T)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hκ]; nlinarith

/-- `∫_0^∞e^{-zT}T dT=z⁻²`. -/
theorem m6_integral_lin_exp {z : ℝ} (hz : 0<z) :
    (∫ T in Ioi (0:ℝ), Real.exp (-z*T)*T)=1/z^2 := by
  have h := laplace_primitive (h:=fun _ => (1:ℝ)) continuous_const le_rfl hz
    (C:=1) (fun T _ => by simp)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
  rw [h, m6_integral_exp_Ioi_zero hz]; field_simp

theorem m6_lin_exp_integrable {z : ℝ} (hz : 0<z) :
    IntegrableOn (fun T => Real.exp (-z*T)*T) (Ioi 0) := by
  have := m6_primitive_weight_integrable (h:=fun _ => (1:ℝ)) continuous_const le_rfl hz
    (C:=1) (fun T _ => by simp)
  refine this.congr_fun (fun T _ => ?_) measurableSet_Ioi
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]; ring

/-- `∫_0^∞e^{-zT}∫_0^T(T-u)S(u)du dT=z⁻²∫_0^∞e^{-zT}S(T)dT`. -/
theorem laplace_triangle {S : ℝ → ℝ} (hS : Continuous S) {C : ℝ} (hC : ∀ u, |S u|≤C)
    {z : ℝ} (hz : 0<z) :
    (∫ T in Ioi (0:ℝ), Real.exp (-z*T)*∫ u in (0:ℝ)..T, (T-u)*S u)=
      1/z^2*∫ T in Ioi (0:ℝ), Real.exp (-z*T)*S T := by
  have hC0 : 0≤C := (abs_nonneg _).trans (hC 0)
  let Φ := fun T : ℝ => ∫ u in (0:ℝ)..T, S u
  have hΦ : Continuous Φ := intervalIntegral.continuous_primitive (fun _ _ => hS.intervalIntegrable _ _) 0
  have hb0 : ∀ T, 0≤T → |S T|≤C*Real.exp (0*T) := fun T _ => by simpa using hC T
  have hκ : 0<z/2 := half_pos hz
  have hbΦ : ∀ T, 0≤T → |Φ T|≤C/(z/2)*Real.exp (z/2*T) := by
    intro T hT
    have h1 := m6_primitive_bound (h:=S) le_rfl hb0 hT
    simp only [zero_mul, Real.exp_zero, mul_one] at h1
    calc |Φ T|≤C*T := h1
      _ ≤ C*(1/(z/2)*Real.exp (z/2*T)) := mul_le_mul_of_nonneg_left (m6_lin_le_exp hκ) hC0
      _ = _ := by ring
  have e : ∀ T, 0≤T → (∫ u in (0:ℝ)..T, (T-u)*S u)=∫ r in (0:ℝ)..T, Φ r := by
    intro T hT
    exact (integrated_prefix_triangle hS.measurable (fun u => by rw [Real.norm_eq_abs]; exact hC u) hT).symm
  have step : (∫ T in Ioi (0:ℝ), Real.exp (-z*T)*∫ u in (0:ℝ)..T, (T-u)*S u)=
      ∫ T in Ioi (0:ℝ), Real.exp (-z*T)*∫ r in (0:ℝ)..T, Φ r :=
    setIntegral_congr_fun measurableSet_Ioi fun T hT => by rw [e T (le_of_lt hT)]
  rw [step, laplace_primitive hΦ hκ.le (by linarith) hbΦ, laplace_primitive hS le_rfl hz hb0]
  ring

/-- **Abstract (234).** If `V_T=½-K∫_0^T(1-u/T)S(u)du` for `T>0`, then
`∫_0^∞ye^{-y}V_{y/z}dy=½-K∫_0^∞e^{-zu}S(u)du`. -/
theorem laplace_record {S V : ℝ → ℝ} (hS : Continuous S) {C : ℝ} (hC : ∀ u, |S u|≤C) {K : ℝ}
    (hV : ∀ T, 0<T → V T=1/2-K*∫ u in (0:ℝ)..T, (1-u/T)*S u) {z : ℝ} (hz : 0<z) :
    (∫ y in Ioi (0:ℝ), y*Real.exp (-y)*V (y/z))=1/2-K*∫ u in Ioi (0:ℝ), Real.exp (-z*u)*S u := by
  have hC0 : 0≤C := (abs_nonneg _).trans (hC 0)
  let F := fun y : ℝ => y*Real.exp (-y)*V (y/z)
  have sub := integral_comp_mul_left_Ioi F 0 hz
  rw [mul_zero, smul_eq_mul] at sub
  have hF : (∫ y in Ioi (0:ℝ), F y)=z*∫ T in Ioi (0:ℝ), F (z*T) := by
    rw [sub, ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul]
  change (∫ y in Ioi (0:ℝ), F y)=_
  rw [hF]
  let Φ2 := fun T : ℝ => ∫ u in (0:ℝ)..T, (T-u)*S u
  have pt : ∀ T ∈ Ioi (0:ℝ), F (z*T)=z*(1/2*(Real.exp (-z*T)*T))-z*K*(Real.exp (-z*T)*Φ2 T) := by
    intro T hT
    have hT0 : 0<T := hT
    simp only [F, Φ2]
    rw [show z*T/z=T by field_simp, hV T hT0, show -(z*T)=-z*T by ring]
    have : T*∫ u in (0:ℝ)..T, (1-u/T)*S u=∫ u in (0:ℝ)..T, (T-u)*S u := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext u; field_simp
    rw [← this]; ring
  -- integrabilities
  have i1 : IntegrableOn (fun T => Real.exp (-z*T)*T) (Ioi 0) := by
    have := m6_primitive_weight_integrable (h:=fun _ => (1:ℝ)) continuous_const le_rfl hz
      (C:=1) (fun T _ => by simp)
    refine this.congr_fun (fun T _ => ?_) measurableSet_Ioi
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]; ring
  have hbS : ∀ T, 0≤T → |S T|≤C*Real.exp (0*T) := fun T _ => by simpa using hC T
  let Φ := fun T : ℝ => ∫ u in (0:ℝ)..T, S u
  have hΦ : Continuous Φ := intervalIntegral.continuous_primitive (fun _ _ => hS.intervalIntegrable _ _) 0
  have hκ : 0<z/2 := half_pos hz
  have hbΦ : ∀ T, 0≤T → |Φ T|≤C/(z/2)*Real.exp (z/2*T) := by
    intro T hT
    have h1 := m6_primitive_bound (h:=S) le_rfl hbS hT
    simp only [zero_mul, Real.exp_zero, mul_one] at h1
    calc |Φ T|≤C*T := h1
      _ ≤ C*(1/(z/2)*Real.exp (z/2*T)) := mul_le_mul_of_nonneg_left (m6_lin_le_exp hκ) hC0
      _ = _ := by ring
  have i2 : IntegrableOn (fun T => Real.exp (-z*T)*Φ2 T) (Ioi 0) := by
    have := m6_primitive_weight_integrable hΦ hκ.le (by linarith : z/2<z) hbΦ
    refine this.congr_fun (fun T hT => ?_) measurableSet_Ioi
    simp only [Φ2, Φ]
    rw [integrated_prefix_triangle hS.measurable (fun u => by rw [Real.norm_eq_abs]; exact hC u)
      (le_of_lt (show (0:ℝ)<T from hT))]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi pt,
    integral_sub ((i1.const_mul (1/2)).const_mul z) ((i2.const_mul (z*K))),
    integral_const_mul, integral_const_mul, integral_const_mul, m6_integral_lin_exp hz]
  have lt : (∫ T in Ioi (0:ℝ), Real.exp (-z*T)*Φ2 T)=1/z^2*∫ T in Ioi (0:ℝ), Real.exp (-z*T)*S T :=
    laplace_triangle hS hC hz
  rw [lt]
  field_simp

/-! ## The physical record and the admittance -/

variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "G" => gibbs n M ν g ε
local notation "P" => preparedLaw n M ν g ε

/-- The bath response of a record of physical length `T`,
`J_T=∂_δ𝔼Q_T/(DT)`; for `g=1` this is M5's `flux233`. -/
def physicalFlux (n M : ℕ) [NeZero M] (ν g ε T : ℝ) : ℝ :=
  deriv (meanPhysicalHeat n M ν g ε T.toNNReal) 0/(area M*T)

omit [NeZero M] in
theorem flux233_physicalFlux (n M : ℕ) [NeZero M] (ν ε T : ℝ) :
    flux233 n M ν ε T=physicalFlux n M ν 1 ε T := rfl

variable (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

/-- M0: `J_T=V_T=½-D⁻¹∫_0^T(1-u/T)C(u)du` and `0≤J_T≤½` for `T>0`. -/
theorem physical_flux_record (hn : 0<n) {T : ℝ} (hT : 0<T) :
    physicalFlux n M ν g ε T=1/2-(1/area M)*∫ u in (0:ℝ)..T, (1-u/T)*sourceCorrelation n M ν g ε u ∧
      physicalFlux n M ν g ε T ∈ Icc (0:ℝ) (1/2) := by
  have hT' : (0:ℝ≥0)<T.toNNReal := Real.toNNReal_pos.mpr hT
  have h1 := physical_net_heat_response (n:=n) (M:=M) hν hg hε hn hT'
  have h2 := equilibrium_V_correlation (n:=n) (M:=M) hν hg hε hn hT'
  simp only [Real.coe_toNNReal _ hT.le] at h1 h2
  unfold physicalFlux
  exact ⟨h1.1.trans h2, h1.2⟩

/-- `⟨B,U_rB⟩=(n/D)C(nr)`, so `C(u)=(D/n)⟨B,U_{u/n}B⟩`. -/
theorem source_correlation_transit (hn : 0<n) (u : ℝ) :
    sourceCorrelation n M ν g ε u=area M/n*transitPair ν g ε (transitSource (n:=n) (M:=M)) transitSource (u/n) := by
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hA : 0<area M := by unfold area; have := NeZero.pos M; positivity
  have hc : Real.sqrt ((n:ℝ)/area M)^2=(n:ℝ)/area M := Real.sq_sqrt (by positivity)
  unfold transitPair microPair sourceCorrelation equilibriumSourceAt transitSource
  rw [show (n:ℝ)*(u/n)=u by field_simp]
  have e : ∀ x y : ℝ, Real.sqrt ((n:ℝ)/area M)*x*(Real.sqrt ((n:ℝ)/area M)*y)=(n:ℝ)/area M*(x*y) := by
    intro x y
    rw [show Real.sqrt ((n:ℝ)/area M)*x*(Real.sqrt ((n:ℝ)/area M)*y)=
      Real.sqrt ((n:ℝ)/area M)^2*(x*y) by ring, hc]
  simp only [e, integral_const_mul]
  simp only [microPath, Real.toNNReal_zero, preparedState_zero hν hg hε]
  field_simp

/-- **R25 (234).** `G_n(λ/n)=∫_0^∞ye^{-y}J_{ny/λ}dy=½-D⁻¹∫_0^∞e^{-(λ/n)u}C(u)du`. -/
theorem width_admittance_record (hn : 0<n) {w : ℝ} (hw : 0<w) :
    widthAdmittance n M ν g ε w=∫ y in Ioi (0:ℝ), y*Real.exp (-y)*physicalFlux n M ν g ε (y/(w/n)) := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hA : 0<area M := by unfold area; have := NeZero.pos M; positivity
  have hB : HasTemperateGrowth (transitSource (n:=n) (M:=M)) := transit_source_temperate
  let c := transitPair ν g ε (transitSource (n:=n) (M:=M)) transitSource
  have hc : Continuous c := transit_pair_continuous hν hg hε hn hB hB
  have hcb := m6_pair_bound hν hg hε hn hB hB
  let S := sourceCorrelation n M ν g ε
  have eS : ∀ u, S u=area M/n*c (u/n) := source_correlation_transit hν hg hε hn
  have hS : Continuous S := by
    have : S=fun u => area M/n*c (u/n) := funext eS
    rw [this]; exact continuous_const.mul (hc.comp (continuous_id.div_const _))
  have hSb : ∀ u, |S u|≤area M/n*(gibbsNorm ν g ε (transitSource (n:=n) (M:=M))*
      gibbsNorm ν g ε (transitSource (n:=n) (M:=M))) := by
    intro u; rw [eS, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hcb _) (by positivity)
  have hrec := laplace_record hS hSb (K:=1/area M) (V:=physicalFlux n M ν g ε)
    (fun T hT => (physical_flux_record hν hg hε hn hT).1) (div_pos hw hn0)
  rw [hrec]
  unfold widthAdmittance resolventPair
  congr 1
  -- `∫e^{-(w/n)u}C(u)du=D∫e^{-wr}⟨B,U_rB⟩dr`
  have sub := integral_comp_mul_left_Ioi (fun u => Real.exp (-(w/n)*u)*S u) 0 hn0
  rw [mul_zero, smul_eq_mul] at sub
  have e2 : (∫ u in Ioi (0:ℝ), Real.exp (-(w/n)*u)*S u)=
      (n:ℝ)*∫ r in Ioi (0:ℝ), Real.exp (-(w/n)*(n*r))*S (n*r) := by
    rw [sub, ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
  rw [e2]
  have e3 : ∀ r, Real.exp (-(w/n)*(n*r))*S (n*r)=area M/n*(Real.exp (-w*r)*c r) := by
    intro r
    rw [eS, show (n:ℝ)*r/n=r by field_simp, show -(w/n)*(n*r)=-w*r by field_simp]; ring
  simp only [e3, integral_const_mul]
  field_simp
  rfl

/-- `T↦J_T` is continuous at positive record lengths. -/
theorem physical_flux_continuousOn (hn : 0<n) : ContinuousOn (physicalFlux n M ν g ε) (Ioi 0) := by
  have hB : HasTemperateGrowth (transitSource (n:=n) (M:=M)) := transit_source_temperate
  let c := transitPair ν g ε (transitSource (n:=n) (M:=M)) transitSource
  have hc : Continuous c := transit_pair_continuous hν hg hε hn hB hB
  let S := sourceCorrelation n M ν g ε
  have eS : ∀ u, S u=area M/n*c (u/n) := source_correlation_transit hν hg hε hn
  have hS : Continuous S := by
    have : S=fun u => area M/n*c (u/n) := funext eS
    rw [this]; exact continuous_const.mul (hc.comp (continuous_id.div_const _))
  let f := fun T : ℝ => 1/2-(1/area M)*((∫ u in (0:ℝ)..T, S u)-T⁻¹*∫ u in (0:ℝ)..T, u*S u)
  have hf : ContinuousOn f (Ioi 0) := by
    have p1 : Continuous (fun T => ∫ u in (0:ℝ)..T, S u) :=
      intervalIntegral.continuous_primitive (fun _ _ => hS.intervalIntegrable _ _) 0
    have p2 : Continuous (fun T => ∫ u in (0:ℝ)..T, u*S u) :=
      intervalIntegral.continuous_primitive (fun _ _ => (continuous_id.mul hS).intervalIntegrable _ _) 0
    refine continuousOn_const.sub (continuousOn_const.mul (p1.continuousOn.sub ?_))
    exact (continuousOn_inv₀.mono fun T hT => (ne_of_gt (show (0:ℝ)<T from hT))).mul p2.continuousOn
  refine hf.congr fun T hT => ?_
  have hT0 : (0:ℝ)<T := hT
  rw [(physical_flux_record hν hg hε hn hT0).1]
  simp only [f]
  congr 2
  rw [← intervalIntegral.integral_const_mul]
  have k := intervalIntegral.integral_sub (μ:=volume) (a:=0) (b:=T) (hS.intervalIntegrable 0 T)
    (((continuous_id.mul hS).intervalIntegrable 0 T).const_mul T⁻¹)
  simp only [Pi.mul_apply, id] at k
  rw [← k]; congr 1; funext u; simp only [S]; field_simp

end

/-! ## R25 (235) and the identification of the intercept -/

noncomputable section
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (hl : 0<ℓ)

/-- The kinetic measurement at width `α`, R25 (235):
`G^{kin}_ℓ(α)=∫_0^∞ye^{-y}J̄₁(y/α)dy`, with `J̄₁` the crossing response (cross). -/
def kineticWidth (p : 0<ν) (ℓ α : ℝ) : ℝ :=
  ∫ y in Ioi (0:ℝ), y*Real.exp (-y)*(crossingBath p ℓ (y/α)).re

/-- `∫_0^∞ye^{-y}F(y/κ)dy=∫_0^∞κ²te^{-κt}F(t)dt`. -/
theorem m6_rescale (F : ℝ → ℝ) {κ : ℝ} (hκ : 0<κ) :
    (∫ y in Ioi (0:ℝ), y*Real.exp (-y)*F (y/κ))=∫ t in Ioi (0:ℝ), κ^2*t*Real.exp (-κ*t)*F t := by
  have sub := integral_comp_mul_left_Ioi (fun y => y*Real.exp (-y)*F (y/κ)) 0 hκ
  rw [mul_zero, smul_eq_mul] at sub
  rw [show (∫ y in Ioi (0:ℝ), y*Real.exp (-y)*F (y/κ))=κ*∫ t in Ioi (0:ℝ), κ*t*Real.exp (-(κ*t))*F (κ*t/κ) by
    rw [sub, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul], ← integral_const_mul]
  congr 1; funext t
  rw [show κ*t/κ=t by field_simp, show -(κ*t)=-κ*t by ring]; ring

include a scale hd aspect hl in
/-- **R25 (235).** For every sequence `α_n→α>0`, `G_n(α_nε²)→G^{kin}_ℓ(α)`.
In transit units the width is `α_n nε²`. -/
theorem width_kinetic_limit {α : ℕ → ℝ} {α0 : ℝ} (hα0 : 0<α0) (hα : Tendsto α atTop (𝓝 α0)) :
    Tendsto (fun n : ℕ => widthAdmittance n (m n) ν 1 (ε n) (α n*((n:ℝ)*ε n^2))) atTop
      (𝓝 (kineticWidth p ℓ α0)) := by
  let Jbar := fun t : ℝ => (crossingBath p ℓ t).re
  let Jn := fun (n : ℕ) (t : ℝ) => physicalFlux n (m n) ν 1 (ε n) (t/ε n^2)
  let F := fun (n : ℕ) (t : ℝ) => α n^2*t*Real.exp (-α n*t)*Jn n t
  let f := fun t : ℝ => α0^2*t*Real.exp (-α0*t)*Jbar t
  -- eventual positivity
  have hpos : ∀ᶠ n : ℕ in atTop, 0<(n:ℝ)*ε n^2 := scale.eventually (lt_mem_nhds hl)
  have hαI : ∀ᶠ n in atTop, α n ∈ Ioo (α0/2) (2*α0) :=
    hα.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have good : ∀ᶠ n : ℕ in atTop, 0<n ∧ 0<ε n ∧ α n ∈ Ioo (α0/2) (2*α0) := by
    filter_upwards [hpos, hαI] with n h1 h2
    refine ⟨?_, ?_, h2⟩
    · rcases Nat.eq_zero_or_pos n with h|h
      · subst h; simp at h1
      · exact h
    · rcases (a n).eq_or_lt with h|h
      · rw [← h] at h1; simp at h1
      · exact h
  -- the representation `G_n=∫F_n`
  have rep : ∀ᶠ n : ℕ in atTop, widthAdmittance n (m n) ν 1 (ε n) (α n*((n:ℝ)*ε n^2))=
      ∫ t in Ioi (0:ℝ), F n t := by
    filter_upwards [good] with n ⟨hn, he, hαn⟩
    have hαp : 0<α n := by linarith [hαn.1]
    have hn0 : (0:ℝ)<n := by exact_mod_cast hn
    have hw : 0<α n*((n:ℝ)*ε n^2) := by positivity
    rw [width_admittance_record p zero_le_one (a n) hn hw]
    have e : ∀ y, y/(α n*((n:ℝ)*ε n^2)/n)=y/α n/ε n^2 := by
      intro y; field_simp
    simp only [e]
    rw [m6_rescale (fun t => physicalFlux n (m n) ν 1 (ε n) (t/ε n^2)) hαp]
  -- pointwise limit
  have lim : ∀ t, 0<t → Tendsto (fun n => F n t) atTop (𝓝 (f t)) := by
    intro t ht
    have U := r25_233 p a scale hd aspect hl (u:=t/2) (v:=2*t) (half_pos ht) (by linarith)
    have hJ := U.tendsto_at (show t ∈ Icc (t/2) (2*t) from ⟨by linarith, by linarith⟩)
    have hJr := (Complex.continuous_re.tendsto _).comp hJ
    have hJn : Tendsto (fun n => Jn n t) atTop (𝓝 (Jbar t)) := by
      refine hJr.congr fun n => ?_
      simp only [Function.comp_apply, Complex.ofReal_re, Jn, flux233_physicalFlux]
    have hw : Tendsto (fun n => α n^2*t*Real.exp (-α n*t)) atTop (𝓝 (α0^2*t*Real.exp (-α0*t))) :=
      ((hα.pow 2).mul_const t).mul ((Real.continuous_exp.tendsto _).comp ((hα.neg).mul_const t))
    exact hw.mul hJn
  -- domination
  let bound := fun t : ℝ => (2*α0)^2/2*(Real.exp (-(α0/2)*t)*t)
  have hbound : IntegrableOn bound (Ioi 0) := (m6_lin_exp_integrable (half_pos hα0)).const_mul _
  have meas : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) (volume.restrict (Ioi (0:ℝ))) := by
    filter_upwards [good] with n ⟨hn, he, _⟩
    have hc := physical_flux_continuousOn (n:=n) (M:=m n) (ν:=ν) (g:=1) (ε:=ε n) p zero_le_one (a n) hn
    have hJc : ContinuousOn (Jn n) (Ioi 0) :=
      hc.comp (continuous_id.div_const _).continuousOn
        (fun t ht => show (0:ℝ)<t/ε n^2 from div_pos ht (by positivity))
    have : ContinuousOn (F n) (Ioi 0) :=
      ((by fun_prop : Continuous fun t => α n^2*t*Real.exp (-α n*t)).continuousOn).mul hJc
    exact this.aestronglyMeasurable measurableSet_Ioi
  have dom : ∀ᶠ n in atTop, ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), ‖F n t‖≤bound t := by
    filter_upwards [good] with n ⟨hn, he, hαn⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ)<t := ht
    have hT : 0<t/ε n^2 := div_pos ht0 (by positivity)
    have hJ := (physical_flux_record (n:=n) (M:=m n) (ν:=ν) (g:=1) (ε:=ε n) p zero_le_one (a n) hn hT).2
    have hαp : 0<α n := by linarith [hαn.1]
    rw [Real.norm_eq_abs]
    simp only [F, bound, Jn]
    rw [abs_mul, abs_of_nonneg hJ.1, abs_of_nonneg (by positivity)]
    have e1 : α n^2≤(2*α0)^2 := by nlinarith [hαn.2]
    have e2 : Real.exp (-α n*t)≤Real.exp (-(α0/2)*t) := by
      apply Real.exp_le_exp.mpr; nlinarith [hαn.1]
    calc α n^2*t*Real.exp (-α n*t)*physicalFlux n (m n) ν 1 (ε n) (t/ε n^2)
        ≤(2*α0)^2*t*Real.exp (-(α0/2)*t)*(1/2) := by
          gcongr
          · exact hJ.1
          · exact hJ.2
      _ = _ := by ring
  have hDCT := tendsto_integral_filter_of_dominated_convergence bound meas dom hbound
    (ae_restrict_of_forall_mem measurableSet_Ioi lim)
  have hk : kineticWidth p ℓ α0=∫ t in Ioi (0:ℝ), f t := m6_rescale (fun t => (crossingBath p ℓ t).re) hα0
  rw [hk]
  exact hDCT.congr' (rep.mono fun n h => h.symm)

include a scale hd aspect hl in
/-- **M6: positive-width identification of the intercept.** Along the original
scaling with an Estimate 4.1 sequence (`PoissonApproximation`, `g=1`),
(bridge) and (235) give, for every kinetic width `α>0`,
`|𝒢-G^{kin}_ℓ(α)|≤C²αℓ+C√(αℓ)|½-𝒢|^{1/2}`. Consequently
`G^{kin}_ℓ(α)→𝒢` as `α↓0`. Only strictly positive widths are observed. -/
theorem intercept_kinetic_identification {b C 𝒢 : ℝ} (hb : 0<b)
    (A : PoissonApproximation ν 1 (fun n => n) m ε b C 𝒢) :
    (∀ α>0, |𝒢-kineticWidth p ℓ α|≤
        (C*Real.sqrt (α*ℓ))^2+C*Real.sqrt (α*ℓ)*Real.sqrt |1/2-𝒢|) ∧
      Tendsto (kineticWidth p ℓ) (𝓝[>] 0) (𝓝 𝒢) := by
  have bound : ∀ α>0, |𝒢-kineticWidth p ℓ α|≤
      (C*Real.sqrt (α*ℓ))^2+C*Real.sqrt (α*ℓ)*Real.sqrt |1/2-𝒢| := by
    intro α hα
    have hw : Tendsto (fun n : ℕ => α*((n:ℝ)*ε n^2)) atTop (𝓝 (α*ℓ)) := scale.const_mul α
    have br := width_bridge_limit (ν:=ν) (g:=1) p zero_le_one (N:=fun n => n) (Ms:=m) (eps:=ε)
      tendsto_id (Filter.Eventually.of_forall a) hb A (mul_pos hα hl) hw
    have hG := width_kinetic_limit p a scale hd aspect hl (α:=fun _ => α) hα tendsto_const_nhds
    have hgap : Tendsto (fun n : ℕ => |widthAdmittance n (m n) ν 1 (ε n) (α*((n:ℝ)*ε n^2))-
        trialIntercept ν 1 (ε n) (A.trial n)|) atTop (𝓝 |kineticWidth p ℓ α-𝒢|) :=
      (hG.sub A.intercept).abs
    rw [abs_sub_comm]
    refine le_of_forall_pos_le_add fun η hη => le_of_tendsto hgap ?_
    exact br η hη
  refine ⟨bound, ?_⟩
  let fb := fun α : ℝ => (C*Real.sqrt (α*ℓ))^2+C*Real.sqrt (α*ℓ)*Real.sqrt |1/2-𝒢|
  have hfb : Tendsto fb (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fb := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    simpa [fb] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hfb
  filter_upwards [self_mem_nhdsWithin] with α hα
  rw [Real.norm_eq_abs, abs_sub_comm]; exact bound α hα

end
end SlabHeat3D
