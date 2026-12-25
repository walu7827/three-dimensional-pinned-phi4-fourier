import SlabHeat3D.M6StatGraph
import SlabHeat3D.DelayedExit

/-! # M6, R27 §4 (K4): the outgoing trace on the infinite horizon

The Green estimate of R1 is uniform in the horizon, so the outgoing flux of an `L¹` source
is integrable over `(0,∞)×\{k\}`. With the decay `e^{-αs}`, `α>‖A‖`, the delayed outgoing
flux of the global collision field is integrable over source time, observation time and wave.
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

theorem ioi_prod_union : (Ioi (0:ℝ) ×ˢ (univ : Set SlabWave))=⋃ n : ℕ, Ioc (0:ℝ) n ×ˢ univ := by
  ext q
  simp only [mem_prod, mem_Ioi, mem_univ, and_true, mem_iUnion, mem_Ioc]
  exact ⟨fun h => let ⟨n, hn⟩ := exists_nat_ge q.1; ⟨n, h, hn⟩, fun ⟨_, h, _⟩ => h⟩

/-- A uniform bound on every finite horizon gives integrability on the infinite one. -/
theorem horizon_integrable {E : Type} [NormedAddCommGroup E] {g : ℝ × SlabWave → E}
    (hm : AEStronglyMeasurable g Q) {C : ℝ}
    (h : ∀ n : ℕ, Integrable g (Measure.prod W((n:ℝ)) waveLaw) ∧
      (∫ q, ‖g q‖ ∂Measure.prod W((n:ℝ)) waveLaw)≤C) :
    Integrable g Q ∧ (∫ q, ‖g q‖ ∂Q)≤C := by
  have hC : 0 ≤ C := (integral_nonneg fun _ => norm_nonneg _).trans (h 0).2
  have e : Q=(Measure.prod volume waveLaw).restrict (Ioi (0:ℝ) ×ˢ univ) :=
    (Measure.restrict_prod_eq_prod_univ _)
  have en : ∀ n : ℕ, Measure.prod W((n:ℝ)) waveLaw=
      (Measure.prod volume waveLaw).restrict (Ioc (0:ℝ) n ×ˢ univ) :=
    fun n => (Measure.restrict_prod_eq_prod_univ _)
  have dir : Directed (· ⊆ ·) (fun n : ℕ => Ioc (0:ℝ) n ×ˢ (univ : Set SlabWave)) :=
    Monotone.directed_le fun a b hab =>
      prod_mono (Ioc_subset_Ioc_right (Nat.cast_le.mpr hab)) subset_rfl
  have L : (∫⁻ q, ‖g q‖ₑ ∂Q)≤ENNReal.ofReal C := by
    rw [e, ioi_prod_union, setLIntegral_iUnion_of_directed _ dir]
    refine iSup_le fun n => ?_
    rw [← en, ← ofReal_integral_norm_eq_lintegral_enorm (h n).1]
    exact ENNReal.ofReal_le_ofReal (h n).2
  have fin : HasFiniteIntegral g Q := L.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hm, fin⟩, ?_⟩
  rw [integral_norm_eq_lintegral_enorm hm]
  exact ENNReal.toReal_le_of_le_ofReal hC L

include p in
/-- **The Green estimate on the infinite horizon.** -/
theorem green_infinite (hl : 0<ℓ) {f : PacketPoint → ℂ} (m : Measurable f) (i : Integrable f μ) :
    Integrable (exitFlux ν ℓ f) Q ∧ (∫ q, ‖exitFlux ν ℓ f q‖ ∂Q)≤ℓ*((1/2)*(∫ x, ‖f x‖ ∂μ)) :=
  horizon_integrable (exit_flux_meas ν ℓ m).aestronglyMeasurable fun n =>
    let k := exit_green_integral p hl (n:ℝ) m i; ⟨k.1, k.2.1⟩

/-- Insert a source at `b`, on the infinite horizon. -/
theorem delay_infinite {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b : ℝ} (hb : 0≤b) {F : ℝ × SlabWave → E} (i : Integrable F Q) :
    let G := fun q : ℝ × SlabWave => if b<q.1 then F (q.1-b,q.2) else 0
    Integrable G Q ∧ (∫ q, G q ∂Q)=∫ q, F q ∂Q := by
  let S : Set (ℝ × SlabWave) := Prod.fst ⁻¹' Ioi b
  have ms : MeasurableSet S := measurable_fst measurableSet_Ioi
  have h : (fun t : ℝ => t-b) ⁻¹' Ioi 0=Ioi b := by
    ext t; simp only [mem_preimage, mem_Ioi, sub_pos]
  have a := (measurePreserving_sub_right volume b).restrict_preimage (measurableSet_Ioi (a:=0))
  rw [h] at a
  have v : Measure.restrict Q S=Measure.prod (volume.restrict (Ioi b)) waveLaw := by
    have t : Ioi 0 ∩ Ioi b=Ioi b := by
      ext x; simp only [mem_inter_iff, mem_Ioi]
      exact ⟨fun u => u.2, fun u => ⟨hb.trans_lt u, u⟩⟩
    have e : S=Ioi b ×ˢ (univ : Set SlabWave) := by ext; simp [S]
    rw [e, ← Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict measurableSet_Ioi,
      inter_comm, t]
  have law : MeasurePreserving (fun q : ℝ × SlabWave => (q.1-b,q.2)) (Measure.restrict Q S) Q := by
    rw [v]
    exact a.prod (MeasurePreserving.id _)
  let L := fun q : ℝ × SlabWave => F (q.1-b,q.2)
  have e : (fun q : ℝ × SlabWave => if b<q.1 then F (q.1-b,q.2) else 0)=S.indicator L := by
    funext q
    by_cases u : b<q.1 <;> simp [S, L, u]
  dsimp only
  rw [e, integrable_indicator_iff ms, integral_indicator ms]
  exact ⟨law.integrable_comp_of_integrable i, law.hasLaw.integral_comp i.aestronglyMeasurable⟩

/-! ### The delayed outgoing flux of the global field -/

/-- `e^{-αs}` times the delayed outgoing flux of the source emitted at `b`. -/
def delayPsi (p : 0<ν) (ℓ α b : ℝ) (q : ℝ × SlabWave) : ℂ :=
  decay α q.1*delayedFlux ν ℓ (globalField p ℓ) b q

/-- `e^{-αr}` times the outgoing flux of the source at `b`. -/
def laplaceFlux (p : 0<ν) (ℓ α b : ℝ) (q : ℝ × SlabWave) : ℂ :=
  decay α q.1*exitFlux ν ℓ (fun x => globalField p ℓ (b,x)) q

theorem delay_psi_meas : Measurable (Function.uncurry (delayPsi p ℓ α)) :=
  ((decay_cont α).measurable.comp measurable_snd.fst).mul (delayed_flux_meas ν ℓ (global_field_meas p))

theorem laplace_flux_meas : Measurable (Function.uncurry (laplaceFlux p ℓ α)) := by
  have t : Measurable (fun z : ℝ × ℝ × SlabWave => max (z.2.1/ℓ) 0) :=
    (measurable_snd.fst.div_const ℓ).max measurable_const
  have x : Measurable (fun z : ℝ × ℝ × SlabWave => exitPoint z.2.2) :=
    exit_point_meas.comp measurable_snd.snd
  exact ((decay_cont α).measurable.comp measurable_snd.fst).mul
    (((exit_factor_meas ν).comp measurable_snd.snd).mul
      ((ray_energy_meas ν false t x).complex_ofReal.mul
        ((global_field_meas p).comp (measurable_fst.prodMk (slab_ray_meas ν false t x)))))

theorem decay_le_one (hα : 0 ≤ α) {t : ℝ} (ht : 0 ≤ t) : ‖decay α t‖ ≤ 1 := by
  rw [decay_norm, Real.exp_le_one_iff]; nlinarith

theorem q_pos : ∀ᵐ q ∂Q, 0<q.1 := by
  have h : ∀ᵐ t ∂P, 0<t := ae_restrict_mem measurableSet_Ioi
  have k := (Measure.quasiMeasurePreserving_fst : Measure.QuasiMeasurePreserving Prod.fst Q P).ae h
  filter_upwards [k] with q hq using hq

include p in
theorem laplace_flux_slice (hl : 0<ℓ) (hα : 0 ≤ α) {b : ℝ}
    (hb : Integrable (fun x => globalField p ℓ (b,x)) μ) :
    Integrable (laplaceFlux p ℓ α b) Q ∧
      (∫ q, ‖laplaceFlux p ℓ α b q‖ ∂Q)≤ℓ*((1/2)*(∫ x, ‖globalField p ℓ (b,x)‖ ∂μ)) := by
  have mb : Measurable (fun x => globalField p ℓ (b,x)) :=
    (global_field_meas p).comp (measurable_const.prodMk measurable_id)
  have g := green_infinite p hl mb hb
  have bd : ∀ᵐ q ∂Q, ‖laplaceFlux p ℓ α b q‖ ≤ ‖exitFlux ν ℓ (fun x => globalField p ℓ (b,x)) q‖ := by
    filter_upwards [q_pos] with q hq
    rw [laplaceFlux, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (decay_le_one hα hq.le)
  have mm : Measurable (laplaceFlux p ℓ α b) := by
    have := (laplace_flux_meas p (ℓ:=ℓ) (α:=α)).comp
      ((measurable_const : Measurable fun _ : ℝ × SlabWave => b).prodMk measurable_id)
    exact this
  have i : Integrable (laplaceFlux p ℓ α b) Q := g.1.norm.mono' mm.aestronglyMeasurable bd
  exact ⟨i, (integral_mono_ae i.norm g.1.norm bd).trans g.2⟩

theorem delay_psi_eq (b : ℝ) (q : ℝ × SlabWave) :
    delayPsi p ℓ α b q=decay α b*(if b<q.1 then laplaceFlux p ℓ α b (q.1-b,q.2) else 0) := by
  unfold delayPsi delayedFlux laplaceFlux
  by_cases h : b<q.1
  · simp only [h, if_true]
    rw [show q.1=(q.1-b)+b by ring, decay_add]
    simp only [add_sub_cancel_right]; ring
  · simp [h]

include p in
theorem delay_psi_slice (hl : 0<ℓ) (hα : 0 ≤ α) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : Integrable (fun x => globalField p ℓ (b,x)) μ) :
    Integrable (delayPsi p ℓ α b) Q ∧
      (∫ q, ‖delayPsi p ℓ α b q‖ ∂Q)≤Real.exp (-α*b)*(ℓ*((1/2)*(∫ x, ‖globalField p ℓ (b,x)‖ ∂μ))) ∧
      (∫ q, delayPsi p ℓ α b q ∂Q)=decay α b*∫ q, laplaceFlux p ℓ α b q ∂Q := by
  have k := laplace_flux_slice p hl hα hb
  have d := delay_infinite hb0 k.1
  have dn := delay_infinite hb0 k.1.norm
  have e : delayPsi p ℓ α b=fun q => decay α b*(if b<q.1 then laplaceFlux p ℓ α b (q.1-b,q.2) else 0) :=
    funext (delay_psi_eq p b)
  refine ⟨e ▸ d.1.const_mul _, ?_, by rw [e, integral_const_mul, d.2]⟩
  rw [e]
  simp only [norm_mul, decay_norm]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) k.2) (Real.exp_pos _).le
  refine Eq.trans ?_ dn.2
  exact integral_congr_ae (Eventually.of_forall fun q => by by_cases h : b<q.1 <;> simp [h])

/-- **The triple integrability** of `e^{-αs}` times the delayed flux, `α>‖A‖`. -/
theorem delay_psi_integrable (hl : 0<ℓ) (hα : ‖jointCollision p‖<α) :
    Integrable (Function.uncurry (delayPsi p ℓ α)) (Measure.prod P Q) := by
  have hα0 : 0 ≤ α := (norm_nonneg _).trans hα.le
  rw [integrable_prod_iff (delay_psi_meas p).aestronglyMeasurable]
  have sl : ∀ᵐ b ∂P, Integrable (delayPsi p ℓ α b) Q ∧
      (∫ q, ‖delayPsi p ℓ α b q‖ ∂Q)≤Real.exp (-α*b)*
        ((ℓ*((1/2)*(‖jointCollision p‖*(1/2))))*Real.exp (‖jointCollision p‖*b)) := by
    filter_upwards [global_field_slice p hl, ae_restrict_mem measurableSet_Ioi] with b hb h0
    have d := delay_psi_slice p hl hα0 (le_of_lt h0) hb.1
    refine ⟨d.1, d.2.1.trans ?_⟩
    have := hb.2
    have hl' := hl.le
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    nlinarith [Real.exp_pos (‖jointCollision p‖*b)]
  refine ⟨sl.mono fun _ h => h.1, ?_⟩
  refine (decay_growth_integrable hα (ℓ*((1/2)*(‖jointCollision p‖*(1/2))))).mono'
    ((delay_psi_meas p).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
  filter_upwards [sl] with b h
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact h.2

theorem laplace_flux_integrable (hl : 0<ℓ) (hα : ‖jointCollision p‖<α) :
    Integrable (fun z : ℝ × ℝ × SlabWave => decay α z.1*laplaceFlux p ℓ α z.1 z.2) (Measure.prod P Q) := by
  have hα0 : 0 ≤ α := (norm_nonneg _).trans hα.le
  have m : Measurable (fun z : ℝ × ℝ × SlabWave => decay α z.1*laplaceFlux p ℓ α z.1 z.2) :=
    ((decay_cont α).measurable.comp measurable_fst).mul (laplace_flux_meas p)
  rw [integrable_prod_iff m.aestronglyMeasurable]
  have sl : ∀ᵐ b ∂P, Integrable (fun q => decay α b*laplaceFlux p ℓ α b q) Q ∧
      (∫ q, ‖decay α b*laplaceFlux p ℓ α b q‖ ∂Q)≤Real.exp (-α*b)*
        ((ℓ*((1/2)*(‖jointCollision p‖*(1/2))))*Real.exp (‖jointCollision p‖*b)) := by
    filter_upwards [global_field_slice p hl] with b hb
    have d := laplace_flux_slice p hl hα0 hb.1
    refine ⟨d.1.const_mul _, ?_⟩
    simp only [norm_mul, decay_norm]
    rw [integral_const_mul]
    have := hb.2
    have hl' := hl.le
    refine mul_le_mul_of_nonneg_left (d.2.trans ?_) (Real.exp_pos _).le
    nlinarith [Real.exp_pos (‖jointCollision p‖*b)]
  refine ⟨sl.mono fun _ h => h.1, ?_⟩
  refine (decay_growth_integrable hα (ℓ*((1/2)*(‖jointCollision p‖*(1/2))))).mono'
    (m.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
  filter_upwards [sl] with b h
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact h.2

end
end SlabHeat3D
