import SlabHeat3D.DrivenBathFormula

/-! # M6, R27 §4 (K1): causality and growth of the driven time solution

The Duhamel solutions `drivenTime p ℓ B` on the horizons `(0,ℓB]` agree on
common times, so they glue to one solution `drivenGlobal p ℓ` on `(0,∞)`, with
`‖h(t)‖≤½e^{‖A‖t}`. The proof is the iterated (Grönwall) estimate of the
Volterra equation `h=z-∫_0^tU((t-b)/ℓ)Ah(b)db`.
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
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

theorem integral_Ioc_pow (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ b in Ioc 0 t, b^n)=t^(n+1)/(n+1) := by
  rw [← intervalIntegral.integral_of_le ht, integral_pow]; simp

/-- **Homogeneous Grönwall, by iteration.** -/
theorem gronwall_zero {u : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hu0 : ∀ t, 0 ≤ u t)
    (hi : IntegrableOn u (Ioc 0 T)) (h : ∀ᵐ t ∂W(T), u t ≤ K*∫ b in Ioc 0 t, u b) :
    ∀ᵐ t ∂W(T), u t=0 := by
  let φ := fun t => ∫ b in Ioc 0 t, u b
  let M := φ T
  have mono : ∀ t ∈ Icc 0 T, φ t ≤ M := fun t ht =>
    setIntegral_mono_set hi (ae_of_all _ fun b => hu0 b)
      (Eventually.of_forall (Ioc_subset_Ioc_right ht.2))
  have claim : ∀ n : ℕ, ∀ t ∈ Icc 0 T, φ t ≤ M*(K*t)^n/(n.factorial:ℝ) := by
    intro n
    induction n with
    | zero => intro t ht; simpa using mono t ht
    | succ n ih =>
      intro t ht
      have sub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
      have hit : IntegrableOn u (Ioc 0 t) := hi.mono_set sub
      have hpoly : IntegrableOn (fun b => K*(M*(K*b)^n/(n.factorial:ℝ))) (Ioc 0 t) :=
        (by fun_prop : Continuous fun b : ℝ => K*(M*(K*b)^n/(n.factorial:ℝ))).integrableOn_Ioc
      have le1 : φ t ≤ ∫ b in Ioc 0 t, K*(M*(K*b)^n/(n.factorial:ℝ)) := by
        refine setIntegral_mono_ae_restrict hit hpoly ?_
        have h' : ∀ᵐ b ∂W(t), u b ≤ K*φ b :=
          ae_restrict_of_ae_restrict_of_subset sub h
        filter_upwards [h', ae_restrict_mem measurableSet_Ioc] with b hb hb'
        exact hb.trans (mul_le_mul_of_nonneg_left (ih b ⟨hb'.1.le, hb'.2.trans ht.2⟩) hK)
      have e : (∫ b in Ioc 0 t, K*(M*(K*b)^n/(n.factorial:ℝ)))=
          M*(K*t)^(n+1)/((n+1).factorial:ℝ) := by
        have : (fun b => K*(M*(K*b)^n/(n.factorial:ℝ)))=
            fun b => (K*M*K^n/(n.factorial:ℝ))*b^n := by funext b; ring
        rw [this, integral_const_mul, integral_Ioc_pow n ht.1, Nat.factorial_succ]
        push_cast; field_simp; ring
      exact le1.trans e.le
  have hT : 0 ≤ T ∨ T < 0 := le_or_gt 0 T
  have M0 : M=0 := by
    rcases hT with hT|hT
    · have lim : Tendsto (fun n : ℕ => M*(K*T)^n/(n.factorial:ℝ)) atTop (𝓝 0) := by
        have := (FloorSemiring.tendsto_pow_div_factorial_atTop (K*T)).const_mul M
        simpa [mul_div_assoc] using this
      have le : M ≤ 0 := ge_of_tendsto' lim fun n => claim n T ⟨hT, le_rfl⟩
      have ge : 0 ≤ M := setIntegral_nonneg measurableSet_Ioc fun b _ => hu0 b
      linarith
    · show (∫ b in Ioc 0 T, u b)=0
      rw [Ioc_eq_empty (by linarith), Measure.restrict_empty, integral_zero_measure]
  have z := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun b => hu0 b) hi).1 M0
  filter_upwards [z] with t ht using ht

theorem zero_collision_norm (p : 0<ν) (ℓ t : ℝ) : ‖zeroCollisionVector ν ℓ t‖ ≤ 1/2 := by
  have := Lp.norm_le_of_ae_bound (μ:=cellLaw.prod waveLaw) (f:=zeroCollisionVector ν ℓ t)
    (C:=1/2) (by norm_num) (by
      filter_upwards [zero_collision_vector_ae p ℓ t] with x e
      rw [e]; exact zero_collision_bound p ℓ (t,x))
  simpa [measureUnivNNReal] using this

theorem parity_norm_integrable {S : ℝ} (h : ParityTimeSpace S) :
    IntegrableOn (fun b => ‖(h b : H)‖) (Ioc 0 S) := by
  have := ((Lp.memLp h).integrable one_le_two).norm
  simpa using this

theorem m6_flight_integrable (p : 0<ν) {S t : ℝ} (ht : t ≤ S) (h : ParityTimeSpace S) :
    IntegrableOn (fun b => rayTransport p false ((t-b)/ℓ) (jointCollision p (h b : H))) (Ioc 0 t) := by
  have hm : AEStronglyMeasurable (fun b => (h b : H)) W(t) :=
    (continuous_subtype_val.comp_aestronglyMeasurable (Lp.aestronglyMeasurable h)).mono_measure
      (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl)
  have hA : AEStronglyMeasurable (fun b => jointCollision p (h b : H)) W(t) :=
    (jointCollision p).continuous.comp_aestronglyMeasurable hm
  have hq : AEStronglyMeasurable (fun b => (((t-b)/ℓ : ℝ), jointCollision p (h b : H))) W(t) :=
    (((continuous_const.sub continuous_id).div_const ℓ).aestronglyMeasurable).prodMk hA
  have m2 : AEStronglyMeasurable ((fun q : ℝ × H => rayTransport p false q.1 q.2) ∘
      (fun b => (((t-b)/ℓ : ℝ), jointCollision p (h b : H)))) W(t) :=
    (ray_transport_joint p false).comp_aestronglyMeasurable hq
  have meas : AEStronglyMeasurable
      (fun b => rayTransport p false ((t-b)/ℓ) (jointCollision p (h b : H))) W(t) := m2
  refine (((parity_norm_integrable h).mono_set (Ioc_subset_Ioc_right ht)).const_mul
    ‖jointCollision p‖).mono' meas (ae_of_all _ fun b => ?_)
  calc ‖rayTransport p false ((t-b)/ℓ) (jointCollision p (h b : H))‖
      ≤ ‖rayTransport p false ((t-b)/ℓ)‖*‖jointCollision p (h b : H)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1*(‖jointCollision p‖*‖(h b : H)‖) :=
        mul_le_mul (ray_transport_norm p false _) (ContinuousLinearMap.le_opNorm _ _)
          (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem m6_flight_norm_le (p : 0<ν) {S t : ℝ} (ht : t ≤ S) (h : ParityTimeSpace S) :
    ‖∫ b in Ioc 0 t, rayTransport p false ((t-b)/ℓ) (jointCollision p (h b : H))‖ ≤
      ‖jointCollision p‖*∫ b in Ioc 0 t, ‖(h b : H)‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le
    (((parity_norm_integrable h).mono_set (Ioc_subset_Ioc_right ht)).const_mul _)
    (ae_of_all _ fun b => ?_)
  calc ‖rayTransport p false ((t-b)/ℓ) (jointCollision p (h b : H))‖
      ≤ ‖rayTransport p false ((t-b)/ℓ)‖*‖jointCollision p (h b : H)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1*(‖jointCollision p‖*‖(h b : H)‖) :=
        mul_le_mul (ray_transport_norm p false _) (ContinuousLinearMap.le_opNorm _ _)
          (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- `‖h(t)‖≤½+‖A‖∫_0^t‖h‖`. -/
theorem driven_norm_bound (p : 0<ν) (hl : 0<ℓ) {B : ℝ} (hb : 0 ≤ B) :
    ∀ᵐ t ∂W(ℓ*B), ‖(drivenTime p ℓ B t : H)‖ ≤
      1/2+‖jointCollision p‖*∫ b in Ioc 0 t, ‖(drivenTime p ℓ B b : H)‖ := by
  filter_upwards [driven_bulk p hl hb, ae_restrict_mem measurableSet_Ioc] with t e ht
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add (zero_collision_norm p ℓ t)
    (m6_flight_norm_le p ht.2 (drivenTime p ℓ B)))

/-- **Causality.** For `B≤B'` the two Duhamel solutions agree on `(0,ℓB]`. -/
theorem driven_causal (p : 0<ν) (hl : 0<ℓ) {B B' : ℝ} (hb : 0 ≤ B) (hbb : B ≤ B') :
    ∀ᵐ t ∂W(ℓ*B), (drivenTime p ℓ B t : H)=(drivenTime p ℓ B' t : H) := by
  have hb' : 0 ≤ B' := hb.trans hbb
  have sub : Ioc 0 (ℓ*B) ⊆ Ioc 0 (ℓ*B') :=
    Ioc_subset_Ioc_right (mul_le_mul_of_nonneg_left hbb hl.le)
  let h := drivenTime p ℓ B
  let h' := drivenTime p ℓ B'
  let d := fun t => ‖(h t : H)-(h' t : H)‖
  have di : IntegrableOn d (Ioc 0 (ℓ*B)) := by
    have a := parity_norm_integrable h
    have b := (parity_norm_integrable h').mono_set sub
    refine (a.add b).mono' ?_ (ae_of_all _ fun t => ?_)
    swap
    · simp only [d, norm_norm, Pi.add_apply]; exact norm_sub_le _ _
    exact ((continuous_subtype_val.comp_aestronglyMeasurable (Lp.aestronglyMeasurable h)).sub
      ((continuous_subtype_val.comp_aestronglyMeasurable (Lp.aestronglyMeasurable h')).mono_measure
        (Measure.restrict_mono sub le_rfl))).norm
  have key : ∀ᵐ t ∂W(ℓ*B), d t ≤ ‖jointCollision p‖*∫ b in Ioc 0 t, d b := by
    filter_upwards [driven_bulk p hl hb, ae_restrict_of_ae_restrict_of_subset sub (driven_bulk p hl hb'),
      ae_restrict_mem measurableSet_Ioc] with t e e' ht
    have ht' : t ≤ ℓ*B' := ht.2.trans (mul_le_mul_of_nonneg_left hbb hl.le)
    have i1 : IntegrableOn (fun b => rayTransport p false ((t-b)/ℓ) (jointCollision p (h b : H)))
      (Ioc 0 t) := m6_flight_integrable p ht.2 h
    have i2 : IntegrableOn (fun b => rayTransport p false ((t-b)/ℓ) (jointCollision p (h' b : H)))
      (Ioc 0 t) := m6_flight_integrable p ht' h'
    have ed : (h t : H)-(h' t : H)=∫ b in Ioc 0 t,
        rayTransport p false ((t-b)/ℓ) (jointCollision p ((h' b : H)-(h b : H))) := by
      change (drivenTime p ℓ B t : H)-(drivenTime p ℓ B' t : H)=_
      rw [e, e']
      have : (fun b => rayTransport p false ((t-b)/ℓ) (jointCollision p ((h' b : H)-(h b : H))))=
          fun b => rayTransport p false ((t-b)/ℓ) (jointCollision p (h' b : H))-
            rayTransport p false ((t-b)/ℓ) (jointCollision p (h b : H)) := by
        funext b; rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_sub]
      rw [this, integral_sub i2 i1]; abel
    show ‖(h t : H)-(h' t : H)‖ ≤ _
    rw [ed, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((di.mono_set (Ioc_subset_Ioc_right ht.2)).const_mul _)
      (ae_of_all _ fun b => ?_)
    calc ‖rayTransport p false ((t-b)/ℓ) (jointCollision p ((h' b : H)-(h b : H)))‖
        ≤ ‖rayTransport p false ((t-b)/ℓ)‖*‖jointCollision p ((h' b : H)-(h b : H))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1*(‖jointCollision p‖*‖(h' b : H)-(h b : H)‖) :=
          mul_le_mul (ray_transport_norm p false _) (ContinuousLinearMap.le_opNorm _ _)
            (norm_nonneg _) zero_le_one
      _ = ‖jointCollision p‖*d b := by rw [one_mul, norm_sub_rev]
  have z := gronwall_zero (norm_nonneg _) (fun t => norm_nonneg _) di key
  filter_upwards [z] with t ht
  exact sub_eq_zero.1 (norm_eq_zero.1 ht)

theorem exp_integral_identity (K t : ℝ) (ht : 0 ≤ t) :
    K*(∫ b in Ioc 0 t, Real.exp (K*b))=Real.exp (K*t)-1 := by
  rw [← integral_const_mul, ← intervalIntegral.integral_of_le ht]
  have : ∀ x ∈ uIcc 0 t, HasDerivAt (fun b => Real.exp (K*b)) (K*Real.exp (K*x)) x := by
    intro x _
    have := ((hasDerivAt_id x).const_mul K).exp
    convert this using 1; simp [mul_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun b => Real.exp (K*b)) this
    ((by fun_prop : Continuous fun b => K*Real.exp (K*b)).intervalIntegrable _ _)]
  simp

/-- **Growth.** `‖h(t)‖≤½e^{‖A‖t}`. -/
theorem driven_growth (p : 0<ν) (hl : 0<ℓ) {B : ℝ} (hb : 0 ≤ B) :
    ∀ᵐ t ∂W(ℓ*B), ‖(drivenTime p ℓ B t : H)‖ ≤ 1/2*Real.exp (‖jointCollision p‖*t) := by
  set K := ‖jointCollision p‖
  let h := drivenTime p ℓ B
  let g := fun t => 1/2*Real.exp (K*t)
  let δ := fun t => max (‖(h t : H)‖-g t) 0
  have hi := parity_norm_integrable h
  have gi : IntegrableOn g (Ioc 0 (ℓ*B)) :=
    (by fun_prop : Continuous g).integrableOn_Ioc
  have δi : IntegrableOn δ (Ioc 0 (ℓ*B)) := (hi.sub gi).pos_part
  have key : ∀ᵐ t ∂W(ℓ*B), δ t ≤ K*∫ b in Ioc 0 t, δ b := by
    filter_upwards [driven_norm_bound p hl hb, ae_restrict_mem measurableSet_Ioc] with t e ht
    have sub : Ioc 0 t ⊆ Ioc 0 (ℓ*B) := Ioc_subset_Ioc_right ht.2
    have ge : g t=1/2+K*∫ b in Ioc 0 t, g b := by
      have := exp_integral_identity K t ht.1.le
      simp only [g, integral_const_mul]
      linear_combination (-1/2:ℝ)*this
    have m : (∫ b in Ioc 0 t, ‖(h b : H)‖)-(∫ b in Ioc 0 t, g b) ≤ ∫ b in Ioc 0 t, δ b := by
      rw [← integral_sub (hi.mono_set sub) (gi.mono_set sub)]
      exact setIntegral_mono_on ((hi.mono_set sub).sub (gi.mono_set sub)) (δi.mono_set sub)
        measurableSet_Ioc fun b _ => le_max_left _ _
    have δ0 : 0 ≤ ∫ b in Ioc 0 t, δ b := setIntegral_nonneg measurableSet_Ioc fun b _ => le_max_right _ _
    have hK : 0 ≤ K := norm_nonneg _
    refine max_le ?_ (mul_nonneg hK δ0)
    have := mul_le_mul_of_nonneg_left m hK
    change ‖(drivenTime p ℓ B t : H)‖-g t ≤ _
    nlinarith
  have z := gronwall_zero (norm_nonneg _) (fun t => le_max_right _ _) δi key
  filter_upwards [z] with t ht
  have : ‖(h t : H)‖-g t ≤ 0 := by
    have := le_max_left (‖(h t : H)‖-g t) 0
    have e : δ t=0 := ht
    linarith
  change ‖(drivenTime p ℓ B t : H)‖ ≤ g t
  linarith

/-- **The global solution**, read on the horizon `⌈t/ℓ⌉+1`. -/
def drivenGlobal (p : 0<ν) (ℓ : ℝ) (t : ℝ) : H :=
  (drivenTime p ℓ ((⌈t/ℓ⌉₊+1 : ℕ):ℝ) t : H)

theorem driven_global_parity (p : 0<ν) (ℓ t : ℝ) : drivenGlobal p ℓ t ∈ slabParity :=
  (drivenTime p ℓ _ t).2

theorem driven_agree (p : 0<ν) (hl : 0<ℓ) {B B' : ℝ} (hb : 0 ≤ B) (hb' : 0 ≤ B') :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioc 0 (ℓ*B) → t ≤ ℓ*B' →
      (drivenTime p ℓ B t : H)=(drivenTime p ℓ B' t : H) := by
  rcases le_total B B' with h|h
  · have := (ae_restrict_iff' measurableSet_Ioc).1 (driven_causal p hl hb h)
    filter_upwards [this] with t ht h1 _ using ht h1
  · have := (ae_restrict_iff' measurableSet_Ioc).1 (driven_causal p hl hb' h)
    filter_upwards [this] with t ht h1 h2 using (ht ⟨h1.1, h2⟩).symm

theorem driven_global_eq (p : 0<ν) (hl : 0<ℓ) {B : ℝ} (hb : 0 ≤ B) :
    ∀ᵐ t ∂W(ℓ*B), (drivenTime p ℓ B t : H)=drivenGlobal p ℓ t := by
  have all : ∀ᵐ t ∂(volume : Measure ℝ), ∀ m : ℕ, t ∈ Ioc 0 (ℓ*B) → t ≤ ℓ*((m+1 : ℕ):ℝ) →
      (drivenTime p ℓ B t : H)=(drivenTime p ℓ ((m+1 : ℕ):ℝ) t : H) :=
    ae_all_iff.2 fun m => driven_agree p hl hb (by positivity)
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [all] with t ht h1
  refine ht ⌈t/ℓ⌉₊ h1 ?_
  have := Nat.le_ceil (t/ℓ)
  push_cast
  rw [div_le_iff₀ hl] at this
  nlinarith

theorem ioi_union (hl : 0<ℓ) : Ioi (0:ℝ)=⋃ N : ℕ, Ioc 0 (ℓ*N) := by
  ext t
  simp only [mem_Ioi, mem_iUnion, mem_Ioc]
  constructor
  · intro ht
    refine ⟨⌈t/ℓ⌉₊, ht, ?_⟩
    have := Nat.le_ceil (t/ℓ)
    rw [div_le_iff₀ hl] at this
    linarith
  · rintro ⟨N, h, _⟩; exact h

theorem driven_global_meas (p : 0<ν) (hl : 0<ℓ) :
    AEStronglyMeasurable (drivenGlobal p ℓ) (volume.restrict (Ioi 0)) := by
  rw [ioi_union hl, aestronglyMeasurable_iUnion_iff]
  intro N
  exact (continuous_subtype_val.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable (drivenTime p ℓ N))).congr (driven_global_eq p hl (Nat.cast_nonneg N))

theorem driven_global_growth (p : 0<ν) (hl : 0<ℓ) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)), ‖drivenGlobal p ℓ t‖ ≤ 1/2*Real.exp (‖jointCollision p‖*t) := by
  rw [ioi_union hl, ae_restrict_iUnion_iff]
  intro N
  filter_upwards [driven_growth p hl (Nat.cast_nonneg N), driven_global_eq p hl (Nat.cast_nonneg N)]
    with t a e
  rwa [← e]

/-- **The Duhamel equation of the global solution.** -/
theorem driven_global_bulk (p : 0<ν) (hl : 0<ℓ) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)), drivenGlobal p ℓ t=zeroCollisionVector ν ℓ t-
      ∫ b in Ioc 0 t, rayTransport p false ((t-b)/ℓ) (jointCollision p (drivenGlobal p ℓ b)) := by
  rw [ioi_union hl, ae_restrict_iUnion_iff]
  intro N
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have ge := driven_global_eq p hl hN
  filter_upwards [driven_bulk p hl hN, ge, ae_restrict_mem measurableSet_Ioc] with t e g ht
  rw [← g, e]
  congr 1
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  have := (ae_restrict_iff' measurableSet_Ioc).1 ge
  filter_upwards [this] with b hb hbt
  rw [hb ⟨hbt.1, hbt.2.trans ht.2⟩]

end
end SlabHeat3D
