import SlabHeat3D.M6FreeStationary
import SlabHeat3D.M6CollisionReal
import SlabHeat3D.M6Width

/-! # M6, R27 §4: one collision field for all horizons

The windows `drivenSourceField p ℓ N` are glued into one measurable `F(b,x)` with
`F(b,·)=A h(b)` for almost every `b>0`. It represents the collision term on every window, so
it computes every crossing bath (`driven_average_independent`). Its real Laplace transform
`\hat G=α∫_0^∞e^{-αb}\mathrm{Re}F(b,·)db` is `Re(αA\hat h)` almost everywhere.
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
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "HR" => Lp ℝ 2 (cellLaw.prod waveLaw)
variable {ν ℓ α : ℝ} (p : 0<ν)

theorem cell_l1_le_l2 (f : H) : (∫ x, ‖f x‖ ∂μ) ≤ ‖f‖ := by
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f), ← eLpNorm_one_eq_lintegral_enorm,
    Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable f))

/-- The horizon index of time `t`. -/
def globalIndex (ℓ t : ℝ) : ℕ := ⌈t/ℓ⌉₊+1

/-- **The global collision field.** -/
def globalField (p : 0<ν) (ℓ : ℝ) (q : ℝ × PacketPoint) : ℂ :=
  drivenSourceField p ℓ (globalIndex ℓ q.1 : ℝ) q

theorem global_field_meas : Measurable (globalField p ℓ) := by
  have hΦ : Measurable (fun r : (ℝ × PacketPoint) × ℕ => drivenSourceField p ℓ (r.2 : ℝ) r.1) :=
    measurable_from_prod_countable_left (fun n => (driven_source_represents p ℓ (n : ℝ)).1)
  have hc : Measurable fun q : ℝ × PacketPoint => ⌈q.1/ℓ⌉₊ := (measurable_fst.div_const ℓ).nat_ceil
  have hN : Measurable fun q : ℝ × PacketPoint => globalIndex ℓ q.1 := hc.add_const 1
  have := hΦ.comp (measurable_id.prodMk hN)
  unfold globalField
  exact this

theorem global_index_le (hl : 0<ℓ) (t : ℝ) : t ≤ ℓ*(globalIndex ℓ t : ℝ) := by
  have h1 := Nat.le_ceil (t/ℓ)
  have : t/ℓ ≤ (globalIndex ℓ t : ℝ) := by unfold globalIndex; push_cast; linarith
  rw [div_le_iff₀ hl] at this; linarith

/-- `F(b,·)=Ah(b)` for almost every `b>0`. -/
theorem global_field_rep (hl : 0<ℓ) :
    ∀ᵐ b ∂P, (fun x => globalField p ℓ (b,x)) =ᵐ[μ] ⇑(jointCollision p (drivenGlobal p ℓ b)) := by
  have all : ∀ᵐ b ∂(volume : Measure ℝ), ∀ n : ℕ, b ∈ Ioc 0 (ℓ*(n:ℝ)) →
      (fun x => drivenSourceField p ℓ (n:ℝ) (b,x)) =ᵐ[μ]
        ⇑(jointCollision p (drivenTime p ℓ (n:ℝ) b)) :=
    ae_all_iff.2 fun n => (ae_restrict_iff' measurableSet_Ioc).1 (driven_source_represents p ℓ (n:ℝ)).2.2
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [all] with b hb hpos
  exact hb (globalIndex ℓ b) ⟨hpos, global_index_le hl b⟩

theorem global_field_slice (hl : 0<ℓ) :
    ∀ᵐ b ∂P, Integrable (fun x => globalField p ℓ (b,x)) μ ∧
      (∫ x, ‖globalField p ℓ (b,x)‖ ∂μ) ≤ ‖jointCollision p‖*(1/2*Real.exp (‖jointCollision p‖*b)) := by
  filter_upwards [global_field_rep p hl, driven_global_growth p hl] with b hb hg
  refine ⟨((Lp.memLp _).integrable one_le_two).congr hb.symm, ?_⟩
  have hn : (fun x => ‖globalField p ℓ (b,x)‖) =ᵐ[μ]
      fun x => ‖jointCollision p (drivenGlobal p ℓ b) x‖ := hb.mono fun x hx => congrArg norm hx
  rw [integral_congr_ae hn]
  exact (cell_l1_le_l2 _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left hg (norm_nonneg _)))

theorem global_field_window (hl : 0<ℓ) (T : ℝ) :
    Integrable (globalField p ℓ) (Measure.prod W(T) μ) := by
  have mF := global_field_meas p (ℓ:=ℓ)
  rw [integrable_prod_iff mF.aestronglyMeasurable]
  have sl := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioi_self : Ioc 0 T ⊆ Ioi 0)
    (global_field_slice p hl)
  refine ⟨sl.mono fun b h => h.1, ?_⟩
  have sm := (mF.norm.stronglyMeasurable.integral_prod_right' : StronglyMeasurable
      fun b => ∫ x, ‖globalField p ℓ (b,x)‖ ∂μ)
  refine Integrable.mono' (integrable_const (‖jointCollision p‖*(1/2*Real.exp (‖jointCollision p‖*|T|))))
    sm.aestronglyMeasurable ?_
  filter_upwards [sl, ae_restrict_mem measurableSet_Ioc] with b h hb
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine h.2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (by norm_num)) (norm_nonneg _))
  exact hb.2.trans (le_abs_self T)

/-- **The global field represents the collision term on every window.** -/
theorem global_represents (hl : 0<ℓ) {B : ℝ} (hb : 0 ≤ B) :
    RepresentsCollision p (drivenTime p ℓ B) (globalField p ℓ) := by
  refine ⟨global_field_meas p, global_field_window p hl (ℓ*B), ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioi_self : Ioc 0 (ℓ*B) ⊆ Ioi 0)
    (global_field_rep p hl),
    driven_global_eq p hl hb] with b h e
  rw [e]; exact h

/-- **Every crossing bath is read from the global field.** -/
theorem crossing_bath_global (hl : 0<ℓ) {t : ℝ} (ht : 0 ≤ t) :
    crossingBath p ℓ t=bathAverage ν (drivenExit ν ℓ (globalField p ℓ)) t := by
  unfold crossingBath
  exact (driven_average_independent p hl (le_of_eq (by field_simp))
    (global_represents p hl (div_nonneg ht hl.le))).symm

/-- `\hat G(x)=α∫_0^∞e^{-αb}\mathrm{Re}F(b,x)db`, at every point. -/
def fieldLaplace (p : 0<ν) (ℓ α : ℝ) (x : PacketPoint) : ℝ :=
  α*∫ b in Ioi 0, Real.exp (-α*b)*(globalField p ℓ (b,x)).re

theorem field_weighted_meas :
    Measurable (fun q : PacketPoint × ℝ => decay α q.2*globalField p ℓ (q.2,q.1)) :=
  ((decay_cont α).comp continuous_snd).measurable.mul
    ((global_field_meas p).comp (measurable_snd.prodMk measurable_fst))

theorem field_weighted_integrable (hl : 0<ℓ) (hα : ‖jointCollision p‖<α) :
    Integrable (fun q : PacketPoint × ℝ => decay α q.2*globalField p ℓ (q.2,q.1)) (Measure.prod μ P) := by
  have mf := field_weighted_meas p (ℓ:=ℓ) (α:=α)
  rw [integrable_prod_iff' mf.aestronglyMeasurable]
  refine ⟨(global_field_slice p hl).mono fun b h => h.1.const_mul (decay α b), ?_⟩
  have sm := (mf.norm.stronglyMeasurable.integral_prod_left' : StronglyMeasurable
      fun b => ∫ x, ‖decay α b*globalField p ℓ (b,x)‖ ∂μ)
  refine Integrable.mono' (decay_growth_integrable hα (‖jointCollision p‖*(1/2)))
    sm.aestronglyMeasurable ?_
  filter_upwards [global_field_slice p hl] with b h
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [norm_mul, decay_norm]
  rw [integral_const_mul]
  have := mul_le_mul_of_nonneg_left h.2 (Real.exp_pos (-α*b)).le
  linarith

theorem field_laplace_meas : Measurable (fieldLaplace p ℓ α) := by
  have m : Measurable (fun q : PacketPoint × ℝ => Real.exp (-α*q.2)*(globalField p ℓ (q.2,q.1)).re) :=
    (Real.measurable_exp.comp (measurable_snd.const_mul _)).mul
      (Complex.measurable_re.comp ((global_field_meas p).comp (measurable_snd.prodMk measurable_fst)))
  have := (m.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi (0:ℝ)))).measurable
  exact this.const_mul α

/-- **`\hat G=Re(αA\hat h)` almost everywhere.** -/
theorem field_laplace_ae (hl : 0<ℓ) (hα : ‖jointCollision p‖<α) :
    ⇑(realPart ((α:ℂ) • jointCollision p (drivenLaplace p ℓ α))) =ᵐ[μ] fieldLaplace p ℓ α := by
  have hI := driven_laplace_integrable p hl hα
  have e1 : jointCollision p (drivenLaplace p ℓ α)=
      ∫ t in Ioi 0, decay α t • jointCollision p (drivenGlobal p ℓ t) := by
    unfold drivenLaplace
    rw [← (jointCollision p).integral_comp_comm hI]
    simp only [map_smul]
  have hF : IntegrableOn (fun t => decay α t • jointCollision p (drivenGlobal p ℓ t)) (Ioi 0) := by
    have := (jointCollision p).integrable_comp hI
    simpa only [Function.comp_def, map_smul] using this
  have pw := bochner_pointwise hF (field_weighted_integrable p hl hα) (by
    filter_upwards [global_field_rep p hl] with t ht
    filter_upwards [Lp.coeFn_smul (decay α t) (jointCollision p (drivenGlobal p ℓ t)), ht] with x a b
    rw [a, Pi.smul_apply, ← b, smul_eq_mul])
  rw [← e1] at pw
  have hi := (field_weighted_integrable p hl hα).prod_right_ae
  filter_upwards [real_part_ae ((α:ℂ) • jointCollision p (drivenLaplace p ℓ α)),
    Lp.coeFn_smul (α:ℂ) (jointCollision p (drivenLaplace p ℓ α)), pw, hi] with x a b c d
  rw [a, b, Pi.smul_apply, c, smul_eq_mul, Complex.re_ofReal_mul, fieldLaplace]
  congr 1
  have := integral_re d
  simp only [RCLike.re_to_complex] at this
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [decay, Complex.re_ofReal_mul]

end
end SlabHeat3D
