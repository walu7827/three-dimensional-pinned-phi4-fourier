import SlabHeat3D.M6Causal

/-! # M6, R27 §4 (K3): the Laplace transform of the Duhamel equation

For `α>‖A‖` the Laplace transform `ĥ=∫_0^∞e^{-αt}h(t)dt` of the global solution
satisfies `ĥ=ẑ-Û(Aĥ)`, with `Ûg=∫_0^∞e^{-αs}U(s/ℓ)g ds` and `ẑ` the transform of
the zero-collision vector. The proof is Fubini on `{0<b≤t}`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "P" => Measure.restrict (volume : Measure ℝ) (Ioi 0)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ α : ℝ}

/-- `e^{-αt}` as a complex scalar. -/
def decay (α t : ℝ) : ℂ := (Real.exp (-α*t) : ℂ)

theorem decay_norm (α t : ℝ) : ‖decay α t‖=Real.exp (-α*t) := by
  rw [decay, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem decay_cont (α : ℝ) : Continuous (decay α) := by unfold decay; fun_prop

theorem decay_add (α s b : ℝ) : decay α (s+b)=decay α b*decay α s := by
  unfold decay; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring

theorem exp_decay_integrable (hα : 0<α) : IntegrableOn (fun t => Real.exp (-α*t)) (Ioi 0) :=
  exp_neg_integrableOn_Ioi 0 hα

theorem decay_integral (hα : 0<α) : (∫ t in Ioi (0:ℝ), Real.exp (-α*t))=1/α := by
  have := integral_exp_mul_Ioi (a:=-α) (by linarith) 0
  rw [this]; simp

theorem decay_growth_integrable {K : ℝ} (hK : K<α) (C : ℝ) :
    IntegrableOn (fun t => Real.exp (-α*t)*(C*Real.exp (K*t))) (Ioi 0) := by
  have : IntegrableOn (fun t => C*Real.exp (-(α-K)*t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (b:=α-K) (by linarith)).const_mul C
  refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
  rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-! ### The transformed transport `Û` -/

theorem ray_laplace_integrable (p : 0<ν) (ℓ : ℝ) (hα : 0<α) (g : H) :
    IntegrableOn (fun s => decay α s • rayTransport p false (s/ℓ) g) (Ioi 0) := by
  have c : Continuous (fun s => decay α s • rayTransport p false (s/ℓ) g) := by
    have h2 : Continuous ((fun q : ℝ × H => rayTransport p false q.1 q.2) ∘
        (fun s : ℝ => ((s/ℓ : ℝ), g))) :=
      (ray_transport_joint p false).comp ((continuous_id.div_const ℓ).prodMk continuous_const)
    have : Continuous (fun s : ℝ => rayTransport p false (s/ℓ) g) := h2
    exact (decay_cont α).smul this
  refine ((exp_decay_integrable hα).mul_const ‖g‖).mono' c.aestronglyMeasurable
    (ae_of_all _ fun s => ?_)
  rw [norm_smul, decay_norm]
  exact mul_le_mul_of_nonneg_left (((rayTransport p false _).le_opNorm g).trans
    (by simpa using mul_le_mul_of_nonneg_right (ray_transport_norm p false (s/ℓ)) (norm_nonneg g)))
    (Real.exp_pos _).le

/-- `Ûg=∫_0^∞e^{-αs}U(s/ℓ)g ds`. -/
def rayLaplaceFun (p : 0<ν) (ℓ α : ℝ) (g : H) : H :=
  ∫ s in Ioi 0, decay α s • rayTransport p false (s/ℓ) g

theorem ray_laplace_bound (p : 0<ν) (ℓ : ℝ) (hα : 0<α) (g : H) :
    ‖rayLaplaceFun p ℓ α g‖ ≤ (1/α)*‖g‖ := by
  unfold rayLaplaceFun
  rw [← decay_integral hα, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((exp_decay_integrable hα).mul_const _) (ae_of_all _ fun s => ?_)
  rw [norm_smul, decay_norm]
  exact mul_le_mul_of_nonneg_left (((rayTransport p false _).le_opNorm g).trans
    (by simpa using mul_le_mul_of_nonneg_right (ray_transport_norm p false (s/ℓ)) (norm_nonneg g)))
    (Real.exp_pos _).le

/-- `Û` as a bounded operator, `‖Û‖≤1/α`. -/
def rayLaplace (p : 0<ν) (ℓ : ℝ) (hα : 0<α) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := rayLaplaceFun p ℓ α
      map_add' := fun f g => by
        unfold rayLaplaceFun
        rw [← integral_add (ray_laplace_integrable p ℓ hα f) (ray_laplace_integrable p ℓ hα g)]
        congr 1; funext s; rw [ContinuousLinearMap.map_add, smul_add]
      map_smul' := fun c f => by
        unfold rayLaplaceFun
        rw [RingHom.id_apply, ← integral_smul]
        congr 1; funext s; rw [ContinuousLinearMap.map_smul, smul_comm] }
    (1/α) (ray_laplace_bound p ℓ hα)

theorem ray_laplace_apply (p : 0<ν) (ℓ : ℝ) (hα : 0<α) (g : H) :
    rayLaplace p ℓ hα g=∫ s in Ioi 0, decay α s • rayTransport p false (s/ℓ) g := rfl

theorem ray_laplace_norm (p : 0<ν) (ℓ : ℝ) (hα : 0<α) : ‖rayLaplace p ℓ hα‖ ≤ 1/α :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-! ### The transformed solution and source -/

theorem zero_collision_meas_time (p : 0<ν) (hl : 0<ℓ) :
    AEStronglyMeasurable (zeroCollisionVector ν ℓ) P := by
  rw [ioi_union hl, aestronglyMeasurable_iUnion_iff]
  intro N
  exact (zero_collision_vector_mem p ℓ N).aestronglyMeasurable

theorem free_laplace_integrable (p : 0<ν) (hl : 0<ℓ) (hα : 0<α) :
    IntegrableOn (fun t => decay α t • zeroCollisionVector ν ℓ t) (Ioi 0) := by
  refine ((exp_decay_integrable hα).mul_const (1/2)).mono'
    ((decay_cont α).aestronglyMeasurable.smul (zero_collision_meas_time p hl))
    (ae_of_all _ fun t => ?_)
  rw [norm_smul, decay_norm]
  exact mul_le_mul_of_nonneg_left (zero_collision_norm p ℓ t) (Real.exp_pos _).le

/-- `ẑ=∫_0^∞e^{-αt}z(t)dt`. -/
def freeLaplace (ν ℓ α : ℝ) : H := ∫ t in Ioi 0, decay α t • zeroCollisionVector ν ℓ t

theorem driven_laplace_integrable (p : 0<ν) (hl : 0<ℓ) (hα : ‖jointCollision p‖<α) :
    IntegrableOn (fun t => decay α t • drivenGlobal p ℓ t) (Ioi 0) := by
  refine (decay_growth_integrable hα (1/2)).mono'
    ((decay_cont α).aestronglyMeasurable.smul (driven_global_meas p hl)) ?_
  filter_upwards [driven_global_growth p hl] with t ht
  rw [norm_smul, decay_norm]
  exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le

/-- `ĥ=∫_0^∞e^{-αt}h(t)dt`. -/
def drivenLaplace (p : 0<ν) (ℓ α : ℝ) : H := ∫ t in Ioi 0, decay α t • drivenGlobal p ℓ t

/-! ### Fubini on `{0<b≤t}` -/

theorem ioi_shift (g : ℝ → H) (b : ℝ) :
    (∫ t in Ioi b, g t)=∫ s in Ioi 0, g (s+b) := by
  have m := measurePreserving_add_right (volume : Measure ℝ) b
  have e := m.setIntegral_image_emb (measurableEmbedding_addRight b) g (Ioi 0)
  rw [image_add_const_Ioi, zero_add] at e
  exact e

theorem driven_laplace_eq (p : 0<ν) (hl : 0<ℓ) (hα : ‖jointCollision p‖<α) :
    drivenLaplace p ℓ α=freeLaplace ν ℓ α-
      rayLaplace p ℓ ((norm_nonneg _).trans_lt hα) (jointCollision p (drivenLaplace p ℓ α)) := by
  set K := ‖jointCollision p‖
  have hα0 : 0<α := (norm_nonneg _).trans_lt hα
  let h := drivenGlobal p ℓ
  let G := fun t b => rayTransport p false ((t-b)/ℓ) (jointCollision p (h b))
  let I := fun t => ∫ b in Ioc 0 t, G t b
  have hz := free_laplace_integrable p hl hα0
  have hh := driven_laplace_integrable p hl hα
  -- the Duhamel identity, transformed termwise
  have ae1 : ∀ᵐ t ∂P, decay α t • I t=decay α t • zeroCollisionVector ν ℓ t-decay α t • h t := by
    filter_upwards [driven_global_bulk p hl] with t e
    rw [← smul_sub]; congr 1
    change I t=zeroCollisionVector ν ℓ t-h t
    rw [show h t=drivenGlobal p ℓ t from rfl, e]; abel
  have hI : IntegrableOn (fun t => decay α t • I t) (Ioi 0) := (hz.sub hh).congr (ae1.mono fun t e => e.symm)
  have step1 : drivenLaplace p ℓ α=freeLaplace ν ℓ α-∫ t in Ioi 0, decay α t • I t := by
    rw [integral_congr_ae ae1, integral_sub hz hh]; unfold drivenLaplace freeLaplace; abel
  refine step1.trans (congrArg (freeLaplace ν ℓ α - ·) ?_)
  -- Fubini
  let F := fun (q : ℝ × ℝ) => {q : ℝ × ℝ | q.2 ≤ q.1}.indicator
    (fun q => decay α q.1 • G q.1 q.2) q
  have hhm : AEStronglyMeasurable (fun q : ℝ × ℝ => h q.2) (Measure.prod P P) := (driven_global_meas p hl).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hq : AEStronglyMeasurable (fun q : ℝ × ℝ => (((q.1-q.2)/ℓ : ℝ), jointCollision p (h q.2)))
      (Measure.prod P P) :=
    (((continuous_fst.sub continuous_snd).div_const ℓ).aestronglyMeasurable).prodMk
      ((jointCollision p).continuous.comp_aestronglyMeasurable hhm)
  have m2 : AEStronglyMeasurable ((fun q : ℝ × H => rayTransport p false q.1 q.2) ∘
      (fun q : ℝ × ℝ => (((q.1-q.2)/ℓ : ℝ), jointCollision p (h q.2)))) (Measure.prod P P) :=
    (ray_transport_joint p false).comp_aestronglyMeasurable hq
  have Gm : AEStronglyMeasurable (fun q : ℝ × ℝ => G q.1 q.2) (Measure.prod P P) := m2
  have Fm : AEStronglyMeasurable F (Measure.prod P P) :=
    (((decay_cont α).comp continuous_fst).aestronglyMeasurable.smul Gm).indicator
      (measurableSet_le measurable_snd measurable_fst)
  let Φ := fun (q : ℝ × ℝ) => {q : ℝ × ℝ | q.2 ≤ q.1}.indicator
    (fun q => Real.exp (-α*q.1)*(K*(1/2*Real.exp (K*q.2)))) q
  have Fb : ∀ᵐ q ∂(Measure.prod P P), ‖F q‖ ≤ Φ q := by
    have := (Measure.quasiMeasurePreserving_snd (μ:=(volume.restrict (Ioi (0:ℝ)) : Measure ℝ))).ae
      (driven_global_growth p hl)
    filter_upwards [this] with q hq
    simp only [F, Φ, indicator]
    split_ifs
    · rw [norm_smul, decay_norm]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      calc ‖G q.1 q.2‖ ≤ ‖rayTransport p false ((q.1-q.2)/ℓ)‖*‖jointCollision p (h q.2)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1*(K*‖h q.2‖) := mul_le_mul (ray_transport_norm p false _)
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
        _ ≤ K*(1/2*Real.exp (K*q.2)) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    · simp
  have Φm : Measurable Φ := by
    refine Measurable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
    fun_prop
  have Φ0 : ∀ q, 0 ≤ Φ q := fun q => by
    simp only [Φ, indicator]; split_ifs
    · have := norm_nonneg (jointCollision p); positivity
    · exact le_rfl
  -- integrability of the dominating function
  have Φsec : ∀ b, 0<b → (fun t => Φ (t,b))=
      (Ici b).indicator (fun t => Real.exp (-α*t)*(K*(1/2*Real.exp (K*b)))) := by
    intro b _; funext t; simp only [Φ, indicator, mem_setOf_eq, mem_Ici]
  have Φint : ∀ b, 0<b → (∫ t in Ioi 0, Φ (t,b))=(K/(2*α))*Real.exp (-(α-K)*b) := by
    intro b hb
    rw [Φsec b hb, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      show Ici b ∩ Ioi (0:ℝ)=Ici b from inter_eq_left.2 (Ici_subset_Ioi.2 hb),
      integral_Ici_eq_integral_Ioi, integral_mul_const, integral_exp_mul_Ioi (by linarith) b]
    have : Real.exp (-(α-K)*b)=Real.exp (-α*b)*Real.exp (K*b) := by rw [← Real.exp_add]; ring_nf
    rw [this]; field_simp
  have Φi : Integrable Φ (Measure.prod P P) := by
    rw [integrable_prod_iff' Φm.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
      rw [Φsec b hb]
      exact ((exp_decay_integrable hα0).mul_const _).indicator measurableSet_Ici
    · have e : (fun b => ∫ t, ‖Φ (t,b)‖ ∂P) =ᵐ[P] fun b => (K/(2*α))*Real.exp (-(α-K)*b) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
        rw [← Φint b hb]
        exact integral_congr_ae (ae_of_all _ fun t => by
          show ‖Φ (t,b)‖=Φ (t,b); rw [Real.norm_eq_abs, abs_of_nonneg (Φ0 _)])
      exact (Integrable.congr ((exp_neg_integrableOn_Ioi 0 (b:=α-K) (by linarith)).const_mul _) e.symm)
  have Fi : Integrable F (Measure.prod P P) := Φi.mono' Fm Fb
  -- the t-sections of F: the transformed Duhamel integral
  have tsec : ∀ t, 0<t → (∫ b in Ioi 0, F (t,b))=decay α t • I t := by
    intro t ht
    have : (fun b => F (t,b))=(Iic t).indicator (fun b => decay α t • G t b) := by
      funext b; simp only [F, indicator, mem_setOf_eq, mem_Iic]
    rw [this, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioi, integral_smul]
  -- the b-sections of F: the transformed transport
  have bsec : ∀ b, 0<b → (∫ t in Ioi 0, F (t,b))=
      decay α b • rayLaplace p ℓ hα0 (jointCollision p (h b)) := by
    intro b hb
    have : (fun t => F (t,b))=(Ici b).indicator (fun t => decay α t • G t b) := by
      funext t; simp only [F, indicator, mem_setOf_eq, mem_Ici]
    rw [this, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      show Ici b ∩ Ioi (0:ℝ)=Ici b from inter_eq_left.2 (Ici_subset_Ioi.2 hb),
      integral_Ici_eq_integral_Ioi, ioi_shift, ray_laplace_apply, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [G, add_sub_cancel_right, decay_add, mul_smul]
  calc (∫ t in Ioi 0, decay α t • I t)=∫ t in Ioi 0, ∫ b in Ioi 0, F (t,b) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => (tsec t ht).symm
    _ = ∫ b in Ioi 0, ∫ t in Ioi 0, F (t,b) := integral_integral_swap Fi
    _ = ∫ b in Ioi 0, decay α b • rayLaplace p ℓ hα0 (jointCollision p (h b)) :=
        setIntegral_congr_fun measurableSet_Ioi fun b hb => bsec b hb
    _ = ∫ b in Ioi 0, ((rayLaplace p ℓ hα0).comp (jointCollision p)) (decay α b • h b) := by
        refine integral_congr_ae (ae_of_all _ fun b => ?_)
        show decay α b • rayLaplace p ℓ hα0 (jointCollision p (h b))=
          rayLaplace p ℓ hα0 (jointCollision p (decay α b • h b))
        rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
    _ = _ := by
        rw [ContinuousLinearMap.integral_comp_comm _ hh]; rfl

end
end SlabHeat3D
