import SlabHeat3D.M6ExitLaplace

/-! # M6, R27 §4 (K4): the readout

`G_ℓ^{kin}(α)=Re\\,α\\int_0^∞e^{-αs}K(s)ds` with `K(s)=∫_k` the outgoing bath density.
The free part gives `h^f` at the outgoing face, the delayed part `\\mathcal R\\hat G` there,
so `G_ℓ^{kin}(α)=∫_k e_k(t_k-h^c(\\text{exit}_k))`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal InnerProductSpace
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "P" => Measure.restrict (volume : Measure ℝ) (Ioi 0)
local notation "μ" => cellLaw.prod waveLaw
local notation "Q" => Measure.prod (Measure.restrict (volume : Measure ℝ) (Ioi 0)) waveLaw
variable {ν ℓ α : ℝ} (p : 0<ν)

/-! ### From the time average to the Laplace transform -/

theorem step_integrable (hα : 0<α) (s : ℝ) :
    IntegrableOn (fun t => Real.exp (-α*t)*(if s ≤ t then (1:ℝ) else 0)) (Ioi 0) := by
  refine (exp_decay_integrable hα).mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact ((Real.measurable_exp.comp (measurable_id.const_mul _)).mul
      (Measurable.ite measurableSet_Ici measurable_const measurable_const)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    split_ifs <;> simp

/-- **`∫_0^∞ye^{-y}Re\\frac1{t}∫_0^tK|_{t=y/α}dy=Re\\,α∫_0^∞e^{-αs}K(s)ds`.** -/
theorem cesaro_laplace (hα : 0<α) {K : ℝ → ℂ} (hm : Measurable K)
    (hK : Integrable (fun s => decay α s*K s) P) :
    (∫ y in Ioi (0:ℝ), y*Real.exp (-y)*((∫ s in Ioc 0 (y/α), K s)/((y/α:ℝ):ℂ)).re)=
      ((α:ℂ)*∫ s in Ioi 0, decay α s*K s).re := by
  rw [m6_rescale (fun t => ((∫ s in Ioc 0 t, K s)/(t:ℂ)).re) hα]
  let f : ℝ × ℝ → ℂ := fun z => decay α z.1*(if z.2 ≤ z.1 then K z.2 else 0)
  have fm : Measurable f :=
    ((decay_cont α).measurable.comp measurable_fst).mul
      (Measurable.ite (measurableSet_le measurable_snd measurable_fst) (hm.comp measurable_snd)
        measurable_const)
  have fn : ∀ z : ℝ × ℝ, ‖f z‖=‖K z.2‖*(Real.exp (-α*z.1)*(if z.2 ≤ z.1 then (1:ℝ) else 0)) := by
    intro z; simp only [f, norm_mul, decay_norm]; split_ifs <;> simp; ring
  have fi : Integrable f (Measure.prod P P) := by
    rw [integrable_prod_iff' fm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s => ?_, ?_⟩
    · refine ((step_integrable hα s).const_mul ‖K s‖).mono' (fm.comp (measurable_id.prodMk
        measurable_const)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      rw [fn]
    · refine (hK.norm.div_const α).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      simp only [fn]
      rw [integral_const_mul, step_laplace hα (le_of_lt hs), norm_mul, decay_norm]; ring
  have inner_s : ∀ t, (∫ s in Ioi 0, f (t,s))=decay α t*∫ s in Ioc 0 t, K s := by
    intro t
    have e : (fun s => f (t,s))=fun s => decay α t*(Iic t).indicator K s := by
      funext s; simp only [f, indicator, mem_Iic]
    rw [e, integral_const_mul, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  have inner_t : ∀ s ∈ Ioi (0:ℝ), (∫ t in Ioi 0, f (t,s))=K s*((Real.exp (-α*s)/α:ℝ):ℂ) := by
    intro s hs
    have e : (fun t => f (t,s))=fun t => K s*((Real.exp (-α*t)*(if s ≤ t then (1:ℝ) else 0):ℝ):ℂ) := by
      funext t; simp only [f, decay]; split_ifs <;> simp; ring
    rw [e, integral_const_mul, integral_complex_ofReal, step_laplace hα (le_of_lt hs)]
  have swap := integral_integral_swap (f:=fun t s => f (t,s)) fi
  have gi : Integrable (fun t => ((α^2:ℝ):ℂ)*∫ s in Ioi 0, f (t,s)) P := fi.integral_prod_left.const_mul _
  have e1 : (∫ t in Ioi (0:ℝ), α^2*t*Real.exp (-α*t)*((∫ s in Ioc 0 t, K s)/(t:ℂ)).re)=
      ∫ t in Ioi (0:ℝ), (((α^2:ℝ):ℂ)*∫ s in Ioi 0, f (t,s)).re := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0<t) => ?_
    rw [inner_s, Complex.div_ofReal_re, ← mul_assoc, decay, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
    field_simp
  have ir := integral_re gi
  simp only [RCLike.re_to_complex] at ir
  rw [e1, ir, integral_const_mul, swap,
    setIntegral_congr_fun measurableSet_Ioi inner_t]
  have e2 : (fun s => K s*((Real.exp (-α*s)/α:ℝ):ℂ))=fun s => ((1/α:ℝ):ℂ)*(decay α s*K s) := by
    funext s; simp only [decay]; push_cast; ring
  rw [e2, integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul,
    show α^2*(1/α)=α by field_simp]

/-! ### The outgoing bath density -/

/-- The real outgoing weight `e_k=σ_kv_k(1-R_k)/2`. -/
def exitFactorR (ν : ℝ) (w : SlabWave) : ℝ :=
  impactSignR (exitSide w)*(exitSpeed ν w*(1-exitReflection ν w)/2)

theorem exit_factor_real (w : SlabWave) : exitFactor ν w=(exitFactorR ν w:ℂ) := by
  unfold exitFactor exitFactorR; rw [impact_sign_real]; push_cast; ring

theorem exit_factor_r_meas : Measurable (exitFactorR ν) :=
  ((measurable_of_finite impactSignR).comp exit_side_meas).mul
    (((exit_speed_meas ν).mul (measurable_const.sub (exit_reflection_meas ν))).div_const 2)

/-- The outgoing bath density of the global field. -/
def bathD (p : 0<ν) (ℓ : ℝ) (q : ℝ × SlabWave) : ℂ :=
  bathDensity ν (drivenExit ν ℓ (globalField p ℓ)) q

theorem delayed_eq_source (q : ℝ × SlabWave) :
    (fun b => delayedFlux ν ℓ (globalField p ℓ) b q)=
      (Iio q.1).indicator (fun b => exitFactor ν q.2*exitSource ν ℓ (globalField p ℓ) q b) := by
  funext b
  by_cases h : b<q.1 <;> simp [delayedFlux, h, exitFlux, exitSource]

theorem bath_split0 (q : ℝ × SlabWave) :
    bathD p ℓ q=bathDensity ν (freeExit ν ℓ) q+∫ b in Ioi 0, delayedFlux ν ℓ (globalField p ℓ) b q := by
  rw [delayed_eq_source, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_const_mul]
  unfold bathD bathDensity drivenExit; ring

theorem bath_split (q : ℝ × SlabWave) :
    decay α q.1*bathD p ℓ q=decay α q.1*bathDensity ν (freeExit ν ℓ) q+
      ∫ b in Ioi 0, delayPsi p ℓ α b q := by
  rw [bath_split0, mul_add]
  unfold delayPsi; rw [integral_const_mul]

theorem free_bath_meas (p : 0<ν) : Measurable (bathDensity ν (freeExit ν ℓ)) :=
  ((exit_factor_meas ν).comp measurable_snd).mul
    (((((measurable_of_finite impactSign).comp exit_side_meas).comp measurable_snd).div_const 2).sub
      ((zero_collision_meas p ℓ).comp (measurable_fst.prodMk (exit_point_meas.comp measurable_snd))))

theorem bath_d_meas : Measurable (bathD p ℓ) := by
  have h : StronglyMeasurable (fun q : ℝ × SlabWave =>
      ∫ b in Ioi 0, delayedFlux ν ℓ (globalField p ℓ) b q) :=
    (delayed_flux_meas ν ℓ (global_field_meas p)).stronglyMeasurable.integral_prod_left'
  have e : bathD p ℓ=fun q => bathDensity ν (freeExit ν ℓ) q+
      ∫ b in Ioi 0, delayedFlux ν ℓ (globalField p ℓ) b q := funext (bath_split0 p)
  rw [e]
  exact (free_bath_meas p).add h.measurable

include p in
theorem free_bath_bound (q : ℝ × SlabWave) : ‖bathDensity ν (freeExit ν ℓ) q‖ ≤ 1/ν := by
  have R := exit_reflection_mem p q.2
  have s0 := exit_speed_nonneg ν q.2
  have s1 := exit_speed_le p q.2
  have b : ‖freeExit ν ℓ q‖≤1/2 := zero_collision_bound p ℓ (q.1,exitPoint q.2)
  have sn : ∀ s : Bool, ‖impactSign s‖=1 := fun s => by cases s <;> simp [impactSign]
  rw [bathDensity, norm_mul]
  have f1 : ‖exitFactor ν q.2‖ ≤ 1/ν := by
    rw [exitFactor, norm_mul, sn, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by have := R.2; nlinarith)]
    nlinarith [R.1, R.2]
  have f2 : ‖impactSign (exitSide q.2)/2-freeExit ν ℓ q‖ ≤ 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, sn, show ‖(2:ℂ)‖=(2:ℝ) by norm_num]; linarith
  calc _ ≤ 1/ν*1 := mul_le_mul f1 f2 (norm_nonneg _) (by positivity)
    _ = 1/ν := mul_one _

include p in
theorem free_part_integrable (hα : 0<α) :
    Integrable (fun q : ℝ × SlabWave => decay α q.1*bathDensity ν (freeExit ν ℓ) q) Q := by
  have bd : Integrable (fun q : ℝ × SlabWave => Real.exp (-α*q.1)*(1/ν)) Q :=
    (exp_decay_integrable hα).mul_prod (integrable_const (1/ν))
  refine bd.mono' (((decay_cont α).measurable.comp measurable_fst).mul (free_bath_meas p)).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  rw [norm_mul, decay_norm]
  exact mul_le_mul_of_nonneg_left (free_bath_bound p q) (Real.exp_pos _).le

/-- `e^{-αs}K` is integrable over `(0,∞)×\{k\}`. -/
theorem bath_weighted_integrable (hl : 0<ℓ) (hα : ‖jointCollision p‖<α) :
    Integrable (fun q : ℝ × SlabWave => decay α q.1*bathD p ℓ q) Q := by
  have hα0 : 0<α := (norm_nonneg _).trans_lt hα
  have e : (fun q : ℝ × SlabWave => decay α q.1*bathD p ℓ q)=fun q =>
      decay α q.1*bathDensity ν (freeExit ν ℓ) q+∫ b in Ioi 0, delayPsi p ℓ α b q :=
    funext (bath_split p)
  rw [e]
  exact (free_part_integrable p hα0).add (delay_psi_integrable p hl hα).integral_prod_right

/-! ### The free part: `h^f` at the outgoing face -/

theorem exp_ioi (hα : 0<α) : (∫ s in Ioi (0:ℝ), Real.exp (-α*s))=1/α := by
  rw [integral_exp_mul_Ioi (by linarith : -α<0) 0]; simp

include p in
theorem free_value (hα : 0<α) :
    Integrable (fun w => exitFactorR ν w*(impactSignR (exitSide w)/2-freeStat ν ℓ α (exitPoint w))) waveLaw ∧
    ((α:ℂ)*∫ q, decay α q.1*bathDensity ν (freeExit ν ℓ) q ∂Q).re=
      ∫ w, exitFactorR ν w*(impactSignR (exitSide w)/2-freeStat ν ℓ α (exitPoint w)) ∂waveLaw := by
  have i := free_part_integrable p hα (ℓ:=ℓ)
  have ir := integral_re i
  simp only [RCLike.re_to_complex] at ir
  have pw : ∀ q : ℝ × SlabWave, (decay α q.1*bathDensity ν (freeExit ν ℓ) q).re=
      Real.exp (-α*q.1)*(exitFactorR ν q.2*(impactSignR (exitSide q.2)/2-(freeExit ν ℓ q).re)) := by
    intro q
    simp only [decay, bathDensity, exit_factor_real, impact_sign_real]
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    simp; ring
  have ii : Integrable (fun q : ℝ × SlabWave => Real.exp (-α*q.1)*(exitFactorR ν q.2*
      (impactSignR (exitSide q.2)/2-(freeExit ν ℓ q).re))) Q := i.re.congr (Eventually.of_forall pw)
  have inner : ∀ w, α*(∫ s in Ioi 0, Real.exp (-α*s)*(exitFactorR ν w*
      (impactSignR (exitSide w)/2-(freeExit ν ℓ (s,w)).re)))=
      exitFactorR ν w*(impactSignR (exitSide w)/2-freeStat ν ℓ α (exitPoint w)) := by
    intro w
    have fm : Measurable (fun s => (freeExit ν ℓ (s,w)).re) :=
      have h : Measurable fun s : ℝ => ((s,exitPoint w) : ℝ × PacketPoint) := measurable_id.prodMk measurable_const
      Complex.measurable_re.comp ((zero_collision_meas p ℓ).comp h)
    have fi : IntegrableOn (fun s => Real.exp (-α*s)*(freeExit ν ℓ (s,w)).re) (Ioi 0) := by
      refine ((exp_decay_integrable hα).mul_const (1/2)).mono'
        ((Real.measurable_exp.comp (measurable_id.const_mul _)).mul fm).aestronglyMeasurable
        (Eventually.of_forall fun s => ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
        (zero_collision_bound p ℓ (s,exitPoint w))) (Real.exp_pos _).le
    have e : (fun s => Real.exp (-α*s)*(exitFactorR ν w*(impactSignR (exitSide w)/2-(freeExit ν ℓ (s,w)).re)))=
        fun s => exitFactorR ν w*(impactSignR (exitSide w)/2)*Real.exp (-α*s)-
          exitFactorR ν w*(Real.exp (-α*s)*(freeExit ν ℓ (s,w)).re) := by funext s; ring
    rw [e, integral_sub ((exp_decay_integrable hα).const_mul _) (fi.const_mul _), integral_const_mul,
      integral_const_mul, exp_ioi hα]
    have fs : freeStat ν ℓ α (exitPoint w)=α*∫ s in Ioi 0, Real.exp (-α*s)*(freeExit ν ℓ (s,w)).re := rfl
    rw [fs]; field_simp
  refine ⟨(ii.integral_prod_right.const_mul α).congr (Eventually.of_forall inner), ?_⟩
  rw [Complex.re_ofReal_mul, ← ir]
  simp only [pw]
  rw [integral_prod_symm _ ii, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall inner)

/-! ### The delayed part: `\mathcal R\hat G` at the outgoing face -/

/-- The real prefactor of the delayed flux. -/
def delayCoef (ν ℓ α : ℝ) (q : ℝ × SlabWave) : ℝ :=
  Real.exp (-α*q.1)*exitFactorR ν q.2*rayEnergy ν false (max (q.1/ℓ) 0) (exitPoint q.2)

def delayPoint (ν ℓ : ℝ) (q : ℝ × SlabWave) : PacketPoint :=
  slabRay ν false (max (q.1/ℓ) 0) (exitPoint q.2)

theorem laplace_flux_coef (b : ℝ) (q : ℝ × SlabWave) :
    decay α b*laplaceFlux p ℓ α b q=(delayCoef ν ℓ α q:ℂ)*(decay α b*globalField p ℓ (b,delayPoint ν ℓ q)) := by
  simp only [laplaceFlux, exitFlux, delayCoef, delayPoint, decay, exit_factor_real]
  push_cast; ring

theorem delayed_value (hl : 0<ℓ) (hα : ‖jointCollision p‖<α) :
    Integrable (fun w => exitFactorR ν w*rayInt ν ℓ α (fieldLaplace p ℓ α) (exitPoint w)) waveLaw ∧
    ((α:ℂ)*∫ b in Ioi 0, ∫ q, delayPsi p ℓ α b q ∂Q).re=
      ∫ w, exitFactorR ν w*rayInt ν ℓ α (fieldLaplace p ℓ α) (exitPoint w) ∂waveLaw := by
  have hα0 : 0<α := (norm_nonneg _).trans_lt hα
  have LI := laplace_flux_integrable p hl hα
  have s1 : (∫ b in Ioi 0, ∫ q, delayPsi p ℓ α b q ∂Q)=
      ∫ b in Ioi 0, ∫ q, decay α b*laplaceFlux p ℓ α b q ∂Q := by
    refine integral_congr_ae ?_
    filter_upwards [global_field_slice p hl, ae_restrict_mem measurableSet_Ioi] with b hb h0
    rw [(delay_psi_slice p hl hα0.le (le_of_lt h0) hb.1).2.2, integral_const_mul]
  have s2 := integral_integral_swap (f:=fun b q => decay α b*laplaceFlux p ℓ α b q) LI
  have gi : Integrable (fun q => ∫ b in Ioi 0, decay α b*laplaceFlux p ℓ α b q) Q := LI.integral_prod_right
  have ir := integral_re gi
  simp only [RCLike.re_to_complex] at ir
  have s5 : ∀ᵐ q ∂Q, α*(∫ b in Ioi 0, decay α b*laplaceFlux p ℓ α b q).re=
      delayCoef ν ℓ α q*fieldLaplace p ℓ α (delayPoint ν ℓ q) := by
    filter_upwards [LI.prod_left_ae] with q hq
    simp only [laplace_flux_coef p] at hq ⊢
    rw [integral_const_mul, Complex.re_ofReal_mul]
    by_cases hc : delayCoef ν ℓ α q=0
    · simp [hc]
    have hi : Integrable (fun b => decay α b*globalField p ℓ (b,delayPoint ν ℓ q)) P :=
      (hq.const_mul ((delayCoef ν ℓ α q:ℂ)⁻¹)).congr (Eventually.of_forall fun b => by
        simp only; rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hc), one_mul])
    have r := integral_re hi
    simp only [RCLike.re_to_complex] at r
    rw [← r, fieldLaplace]
    simp only [decay, Complex.re_ofReal_mul]
    ring
  have ii : Integrable (fun q => delayCoef ν ℓ α q*fieldLaplace p ℓ α (delayPoint ν ℓ q)) Q :=
    (gi.re.const_mul α).congr s5
  have inner : ∀ w, (∫ r in Ioi 0, delayCoef ν ℓ α (r,w)*fieldLaplace p ℓ α (delayPoint ν ℓ (r,w)))=
      exitFactorR ν w*rayInt ν ℓ α (fieldLaplace p ℓ α) (exitPoint w) := by
    intro w
    rw [rayInt, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0<r) => ?_
    simp only [delayCoef, delayPoint, rayIntegrand, max_eq_left (div_nonneg hr.le hl.le)]
    ring
  refine ⟨ii.integral_prod_right.congr (Eventually.of_forall inner), ?_⟩
  rw [s1, s2, Complex.re_ofReal_mul, ← ir, ← integral_const_mul, integral_congr_ae s5,
    integral_prod_symm _ ii]
  exact integral_congr_ae (Eventually.of_forall inner)

/-! ### The outgoing trace formula -/

/-- **`G_ℓ^{kin}(α)=∫_ke_k(t_k-h^c(\text{exit}_k))`** for `α>‖A‖`. -/
theorem kinetic_exit (hl : 0<ℓ) (hα : ‖jointCollision p‖<α) :
    kineticWidth p ℓ α=
      ∫ w, exitFactorR ν w*(impactSignR (exitSide w)/2-statSol p ℓ α (exitPoint w)) ∂waveLaw := by
  have hα0 : 0<α := (norm_nonneg _).trans_lt hα
  let K := fun s => ∫ w, bathD p ℓ (s,w) ∂waveLaw
  have Km : Measurable K := (bath_d_meas p).stronglyMeasurable.integral_prod_right'.measurable
  have BW := bath_weighted_integrable p hl hα
  have hK : Integrable (fun s => decay α s*K s) P := by
    refine BW.integral_prod_left.congr (Eventually.of_forall fun s => ?_)
    simp only [K]; rw [integral_const_mul]
  have e0 : kineticWidth p ℓ α=∫ y in Ioi (0:ℝ), y*Real.exp (-y)*((∫ s in Ioc 0 (y/α), K s)/((y/α:ℝ):ℂ)).re := by
    unfold kineticWidth
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0<y) => ?_
    rw [crossing_bath_global p hl (div_nonneg hy.le hα0.le)]
    rfl
  have e1 : (∫ s in Ioi 0, decay α s*K s)=∫ q, decay α q.1*bathD p ℓ q ∂Q := by
    rw [integral_prod _ BW]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [K]; rw [integral_const_mul]
  have e2 : (∫ q, decay α q.1*bathD p ℓ q ∂Q)=(∫ q, decay α q.1*bathDensity ν (freeExit ν ℓ) q ∂Q)+
      ∫ b in Ioi 0, ∫ q, delayPsi p ℓ α b q ∂Q := by
    rw [show (fun q : ℝ × SlabWave => decay α q.1*bathD p ℓ q)=fun q =>
        decay α q.1*bathDensity ν (freeExit ν ℓ) q+∫ b in Ioi 0, delayPsi p ℓ α b q from
      funext (bath_split p)]
    have gi : Integrable (fun q => ∫ b in Ioi 0, delayPsi p ℓ α b q) Q :=
      (delay_psi_integrable p hl hα).integral_prod_right
    rw [integral_add (free_part_integrable p hα0) gi, integral_integral_swap (delay_psi_integrable p hl hα)]
  have F := free_value p hα0 (ℓ:=ℓ)
  have D := delayed_value p hl hα
  rw [e0, cesaro_laplace hα0 Km hK, e1, e2, mul_add, Complex.add_re, F.2, D.2, ← integral_add F.1 D.1]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [statSol]; ring

end
end SlabHeat3D
