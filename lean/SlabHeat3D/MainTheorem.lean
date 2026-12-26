import SlabHeat3D.M4WeakFinal
import SlabHeat3D.M7Assembly

/-!
# Theorem 2.1 (`th:main`) and Corollary 2.3 (`cor:measurement`)

The paper's assembly (microscopic.tex §"Identification of the limit"):
- Estimate 4.1 (p) along the slab sequence is `estimate_p` (M3 + M4), used for `n ≥ 1`
  (`shiftTrial`);
- (bridge) at width `λ=αnε²` (`physical_width_bridge`, M6) and Proposition 4.2
  (`width_kinetic_limit`, M5/M6) give `limsup_n|g_n-G_ℓ(α)|\le C\sqrt{αℓ}`; the factor
  `|⟨B,p_n⟩|^{1/2}` of the explicit bridge bound is bounded by the same bridge at `α=1`
  (`intercept_source_bounded`);
- continuity at `α=0` (`m7_kinetic_zero_width`, M7) gives `g_n→G_ℓ(0)` (eq:gn),
  so the intercept is not assumed (`intercept_tendsto`);
- (main) is `physical_observation_limit` (M2) with `𝒢=G_ℓ(0)>0` (`zero_width_pos`), and
  `ℓG_ℓ(0)→K=⟨v,A_-^{-1}v⟩>0` (`m7_r27_262`, `odd_conductivity_pos`).
The model is the one of M4: `ν=g=1`.
-/

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology
noncomputable section

/-- Trials indexed by `n`, from trials indexed by `k=n-1`. -/
def shiftTrial {m : ℕ → ℕ} [∀ n,NeZero (m n)] (q : ∀ k,Phase (k+1) (m (k+1)) → ℝ) :
    ∀ n,Phase n (m n) → ℝ
  | 0 => fun _ => 0
  | k+1 => q k

theorem shift_eventually {m : ℕ → ℕ} [∀ n,NeZero (m n)] (q : ∀ k,Phase (k+1) (m (k+1)) → ℝ)
    (P : ∀ n,(Phase n (m n) → ℝ) → Prop) (h : ∀ᶠ k in atTop,P (k+1) (q k)) :
    ∀ᶠ n in atTop,P n (shiftTrial q n) := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨K+1,fun n hn => ?_⟩
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  exact hK k (by omega)

/-- **Estimate 4.1 (p) along a slab sequence indexed by `n`.** -/
theorem estimate_p_seq {ℓ : ℝ} (hl : 0<ℓ) {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ} {a b : ℝ}
    (ha : 0<a) (hab : ∀ n : ℕ,0<n → a*(n:ℝ) ≤ m n ∧ (m n:ℝ) ≤ b*n) (hε : ∀ n,0 ≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    ∃ bδ C : ℝ,0<bδ ∧ ∃ q : ∀ n,Phase n (m n) → ℝ,(∀ n,HasTemperateGrowth (q n)) ∧
      ∀ᶠ n in atTop,gibbsNorm 1 1 (ε n) (q n) ≤ C ∧
        gibbsNorm 1 1 (ε n) (transitTrialResidual 1 1 (ε n) (q n)) ≤ C*cutError bδ n := by
  have hsh : Tendsto (fun k : ℕ => k+1) atTop atTop := tendsto_add_atTop_nat 1
  obtain ⟨bδ,C,hbδ,q,hq,hev⟩ := estimate_p hl (fun k => k+1) (fun k => m (k+1)) (fun k => ε (k+1))
    a b ha hsh (fun k => hab (k+1) (Nat.succ_pos k)) (fun k => hε (k+1)) (scale.comp hsh)
  refine ⟨bδ,C,hbδ,shiftTrial q,fun n => ?_,?_⟩
  · cases n with
    | zero => exact HasTemperateGrowth.const 0
    | succ k => exact hq k
  · exact shift_eventually q (fun n p => gibbsNorm 1 1 (ε n) p ≤ C ∧
      gibbsNorm 1 1 (ε n) (transitTrialResidual 1 1 (ε n) p) ≤ C*cutError bδ n) hev

section ident
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ℓ : ℝ} {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n) (hl : 0<ℓ)
    {b C : ℝ} (hb : 0<b) (q : ∀ n,Phase n (m n) → ℝ) (hq : ∀ n,HasTemperateGrowth (q n))
    (hev : ∀ᶠ n in atTop,gibbsNorm 1 1 (ε n) (q n) ≤ C ∧
        gibbsNorm 1 1 (ε n) (transitTrialResidual 1 1 (ε n) (q n)) ≤ C*cutError b n)

/-- The bath source paired with the trial. -/
abbrev srcPair (n : ℕ) : ℝ := ∫ x,transitSource x*q n x ∂gibbs n (m n) 1 1 (ε n)

include a scale hl hb hq hev in
/-- **(bridge) at the width `λ=αnε²`**, with `C'=\max(C,1)`: eventually
`|G_n(λ/n)-g_n|\le E^2+E|⟨B,p_n⟩|^{1/2}`, `E=2C'\sqrt{αℓ}`. -/
theorem bridge_at_width {α : ℝ} (hα : 0<α) :
    ∀ᶠ n in atTop,|widthAdmittance n (m n) 1 1 (ε n) (α*((n:ℝ)*ε n^2))-trialIntercept 1 1 (ε n) (q n)| ≤
      (2*max C 1*Real.sqrt (α*ℓ))^2+2*max C 1*Real.sqrt (α*ℓ)*Real.sqrt |srcPair (ε:=ε) q n| := by
  set C' := max C 1 with hC'd
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hαl : 0<α*ℓ := mul_pos hα hl
  have hw : Tendsto (fun n : ℕ => α*((n:ℝ)*ε n^2)) atTop (𝓝 (α*ℓ)) := scale.const_mul α
  have δ0 : Tendsto (fun n : ℕ => cutError b n) atTop (𝓝 0) := cutError_tendsto hb
  have hs0 : 0<Real.sqrt (α*ℓ) := Real.sqrt_pos.2 hαl
  have hEb : Tendsto (fun n : ℕ => (C'*cutError b n+α*((n:ℝ)*ε n^2)*C')/Real.sqrt (α*((n:ℝ)*ε n^2)))
      atTop (𝓝 (C'*Real.sqrt (α*ℓ))) := by
    have h := ((δ0.const_mul C').add (hw.mul_const C')).div (hw.sqrt) hs0.ne'
    have e : (C'*0+α*ℓ*C')/Real.sqrt (α*ℓ)=C'*Real.sqrt (α*ℓ) := by
      rw [mul_zero,zero_add,div_eq_iff hs0.ne']
      nth_rewrite 1 [← Real.sq_sqrt hαl.le]; ring
    rw [e] at h; exact h
  have hlt : C'*Real.sqrt (α*ℓ)<2*C'*Real.sqrt (α*ℓ) := by nlinarith
  filter_upwards [hEb.eventually (gt_mem_nhds hlt),hw.eventually (lt_mem_nhds hαl),hev,
    eventually_ge_atTop 1] with n hEn hwn hn hn1
  obtain ⟨hnt,hnr⟩ := hn
  have br := physical_width_bridge one_pos zero_le_one (a n) (n:=n) (M:=m n) (by omega) (hq n) hwn
  simp only at br
  set w := α*((n:ℝ)*ε n^2)
  set Ek := (gibbsNorm 1 1 (ε n) (transitTrialResidual 1 1 (ε n) (q n))+
    w*gibbsNorm 1 1 (ε n) (q n))/Real.sqrt w
  have hsw : 0<Real.sqrt w := Real.sqrt_pos.2 hwn
  have nz := gibbsNorm_nonneg (ν:=1) (g:=1) (ε:=ε n) (transitTrialResidual 1 1 (ε n) (q n))
  have np := gibbsNorm_nonneg (ν:=1) (g:=1) (ε:=ε n) (q n)
  have hE0 : 0 ≤ Ek := by positivity
  have hEk : Ek ≤ 2*C'*Real.sqrt (α*ℓ) := by
    refine le_trans ?_ hEn.le
    apply div_le_div_of_nonneg_right _ hsw.le
    have h1 : w*gibbsNorm 1 1 (ε n) (q n) ≤ w*C' :=
      mul_le_mul_of_nonneg_left (hnt.trans (le_max_left _ _)) hwn.le
    have h2 : C*cutError b n ≤ C'*cutError b n :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (cutError_nonneg _ _)
    linarith
  have hsc := Real.sqrt_nonneg |srcPair (ε:=ε) q n|
  calc _ ≤ Ek^2+Ek*Real.sqrt |srcPair (ε:=ε) q n| := br
    _ ≤ _ := by
        have := pow_le_pow_left₀ hE0 hEk 2
        nlinarith [mul_le_mul_of_nonneg_right hEk hsc]

include a scale hd aspect hl hb hq hev in
/-- `|⟨B,p_n⟩|^{1/2}` is eventually bounded: the bridge at `α=1` and the convergence of
`G_n(nε²/n)` (Proposition 4.2) bootstrap it. -/
theorem intercept_source_bounded :
    ∃ S : ℝ,∀ᶠ n in atTop,Real.sqrt |srcPair (ε:=ε) q n| ≤ S := by
  set E := 2*max C 1*Real.sqrt (1*ℓ)
  have hE0 : 0 ≤ E := by have := le_max_right C 1; positivity
  set K := |1/2-kineticWidth one_pos ℓ 1|+1
  have hW := width_kinetic_limit one_pos a scale hd aspect hl (α:=fun _ => 1) one_pos tendsto_const_nhds
  have hWK : ∀ᶠ n : ℕ in atTop,|1/2-widthAdmittance n (m n) 1 1 (ε n) (1*((n:ℝ)*ε n^2))| ≤ K := by
    have h := (tendsto_const_nhds (x:=(1/2:ℝ))).sub hW
    have h2 := h.abs.eventually (gt_mem_nhds (show |1/2-kineticWidth one_pos ℓ 1|<K by simp [K]))
    exact h2.mono fun n hn => hn.le
  refine ⟨E+Real.sqrt (K+E^2),?_⟩
  filter_upwards [hWK,bridge_at_width a scale hl hb q hq hev one_pos] with n h1 h2
  have hc : |srcPair (ε:=ε) q n| ≤ E*Real.sqrt |srcPair (ε:=ε) q n|+(K+E^2) := by
    have e : srcPair (ε:=ε) q n=1/2-trialIntercept 1 1 (ε n) (q n) := by
      simp only [srcPair,trialIntercept]; ring
    rw [e]
    have := abs_sub_le (1/2:ℝ) (widthAdmittance n (m n) 1 1 (ε n) (1*((n:ℝ)*ε n^2)))
      (trialIntercept 1 1 (ε n) (q n))
    rw [← e] at this ⊢
    linarith
  exact m6_bootstrap (abs_nonneg _) hE0 (by positivity) hc

include a scale hd aspect hl hb hq hev in
/-- **(eq:gn)** `g_n=½-⟨B,p_n⟩→G_ℓ(0)`: the intercept of Estimate 4.1 converges, by
(bridge), Proposition 4.2 and continuity at `α=0`. -/
theorem intercept_tendsto :
    Tendsto (fun n => trialIntercept 1 1 (ε n) (q n)) atTop (𝓝 (zeroWidth one_pos ℓ)) := by
  obtain ⟨S,hS⟩ := intercept_source_bounded a scale hd aspect hl hb q hq hev
  set C' := max C 1
  set φ : ℝ → ℝ := fun α => (2*C'*Real.sqrt (α*ℓ))^2+2*C'*Real.sqrt (α*ℓ)*S
  have hφ : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous φ := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    simpa [φ] using this
  have hz := m7_kinetic_zero_width one_pos a scale hd aspect hl
  have hsum : Tendsto (fun α => φ α+|kineticWidth one_pos ℓ α-zeroWidth one_pos ℓ|) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (hz.sub_const (zeroWidth one_pos ℓ)).abs
    simpa using hφ.add h2
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨α,hαs,hα⟩ := ((hsum.eventually (gt_mem_nhds (half_pos hη))).and self_mem_nhdsWithin).exists
  have hα0 : 0<α := hα
  have hWα := width_kinetic_limit one_pos a scale hd aspect hl (α:=fun _ => α) hα0 tendsto_const_nhds
  filter_upwards [hWα.eventually (Metric.ball_mem_nhds _ (half_pos hη)),
    bridge_at_width a scale hl hb q hq hev hα0,hS] with n h1 h2 h3
  rw [Real.dist_eq] at h1 ⊢
  have hE0 : 0 ≤ 2*C'*Real.sqrt (α*ℓ) := by have := le_max_right C 1; positivity
  have h2' : |widthAdmittance n (m n) 1 1 (ε n) (α*((n:ℝ)*ε n^2))-trialIntercept 1 1 (ε n) (q n)| ≤ φ α :=
    h2.trans (by simp only [φ]; nlinarith [mul_le_mul_of_nonneg_left h3 hE0])
  have := abs_sub_le (trialIntercept 1 1 (ε n) (q n)) (widthAdmittance n (m n) 1 1 (ε n) (α*((n:ℝ)*ε n^2)))
    (kineticWidth one_pos ℓ α)
  have := abs_sub_le (trialIntercept 1 1 (ε n) (q n)) (kineticWidth one_pos ℓ α) (zeroWidth one_pos ℓ)
  rw [abs_sub_comm] at h2'
  have habs : 0 ≤ |kineticWidth one_pos ℓ α-zeroWidth one_pos ℓ| := abs_nonneg _
  linarith

end ident

/-- **Estimate 4.1** in the form §4.2 uses, with the intercept identified: along every
admissible sequence there is a `PoissonApproximation` with `𝒢=G_ℓ(0)`. -/
theorem poisson_approximation_seq {ℓ : ℝ} (hl : 0<ℓ) {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ}
    {a b : ℝ} (ha : 0<a) (hab : ∀ n : ℕ,0<n → a*(n:ℝ) ≤ m n ∧ (m n:ℝ) ≤ b*n) (hε : ∀ n,0 ≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    ∃ bδ C : ℝ,0<bδ ∧ Nonempty (PoissonApproximation 1 1 (fun n => n) m ε bδ C (zeroWidth one_pos ℓ)) := by
  obtain ⟨bδ,C,hbδ,q,hq,hev⟩ := estimate_p_seq hl ha hab hε scale
  have aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ) ≤ a⁻¹*m n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_inv_mul_iff₀ ha]; exact (hab n hn).1
  exact ⟨bδ,C,hbδ,⟨PoissonApproximation.mk q hq (hev.mono (fun n h => h.1)) (hev.mono (fun n h => h.2))
    (intercept_tendsto hε scale (inv_nonneg.2 ha.le) aspect hl hbδ q hq hev)⟩⟩

/-- **Theorem 2.1 (`th:main`).** Fix `ℓ>0` and `0<β<1/11`, along any sequence with
`a\le M/n\le b`, `ε\ge0`, `nε²→ℓ` (ν=g=1). With `𝒢=G_ℓ(0)` (`zeroWidth`, the minimum of the
zero-width form, strictly positive), uniformly over `lo_n\le s\le\exp((\log n)^β)` with
`lo_n→∞`, all readings `J_t,F_t` of the bath and of every section at `t=ns` converge to `𝒢`;
moreover `ℓ𝒢_ℓ→K=⟨v,A_-^{-1}v⟩\in(0,∞)` as `ℓ→∞`. -/
theorem main_theorem {ℓ β : ℝ} (hl : 0<ℓ) (hβ0 : 0<β) (hβ : β<1/11)
    {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ} {a b : ℝ} (ha : 0<a)
    (hab : ∀ n : ℕ,0<n → a*(n:ℝ) ≤ m n ∧ (m n:ℝ) ≤ b*n) (hε : ∀ n,0 ≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    {lo : ℕ → ℝ} (hlo : Tendsto lo atTop atTop) :
    0<zeroWidth one_pos ℓ ∧
    (∀ η>0,∀ᶠ k in atTop,∀ s : ℝ≥0,lo k ≤ (s:ℝ) → (s:ℝ) ≤ Real.exp (Real.log k^β) →
      let T : ℝ≥0 := k*s
      let Pk := preparedLaw k (m k) 1 1 (ε k)
      (|deriv (meanPhysicalHeat k (m k) 1 1 (ε k) T) 0/(area (m k)*(T:ℝ))-zeroWidth one_pos ℓ|+
          |(∫ z,(recordQ 1 1 (ε k) T (microPath 1 1 (ε k) 0 z))^2 ∂Pk)/(2*area (m k)*(T:ℝ))-
            zeroWidth one_pos ℓ| ≤ η) ∧
        ∀ j : Fin k,
          |deriv (meanPlaneHeat k (m k) 1 1 (ε k) j T) 0/(area (m k)*(T:ℝ))-zeroWidth one_pos ℓ|+
            |(∫ z,(planeHeat 1 j T (microPath 1 1 (ε k) 0 z))^2 ∂Pk)/(2*area (m k)*(T:ℝ))-
              zeroWidth one_pos ℓ| ≤ η) ∧
    Tendsto (fun ℓ => ℓ*zeroWidth one_pos ℓ) atTop (𝓝 (oddConductivity one_pos)) ∧
    0<oddConductivity (one_pos : (0:ℝ)<1) := by
  obtain ⟨bδ,C,hbδ,⟨A⟩⟩ := poisson_approximation_seq hl ha hab hε scale
  have e0 : Tendsto ε atTop (𝓝 0) := EulerSum.eps_zero tendsto_natCast_atTop_atTop hε scale
  have heps : ∀ᶠ k in atTop,0 ≤ ε k ∧ ε k ≤ 1 :=
    (e0.eventually (Iic_mem_nhds one_pos)).mono fun k hk => ⟨hε k,hk⟩
  exact ⟨zero_width_pos one_pos hl,
    physical_observation_limit one_pos zero_le_one tendsto_id heps hbδ hβ0 hβ A hlo,
    m7_r27_262 one_pos,odd_conductivity_pos one_pos⟩

/-- `\log n\le\exp((\log n)^{1/22})` eventually: the time `t_n=n\log n` lies in the window of
Theorem 2.1 with `β=1/22`. -/
theorem log_le_window : ∀ᶠ n : ℕ in atTop,Real.log n ≤ Real.exp (Real.log n^(1/22:ℝ)) := by
  have hy : Tendsto (fun n : ℕ => Real.log n^(1/22:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 22).comp hy
  filter_upwards [h0.eventually (gt_mem_nhds one_pos)] with n h
  have hl0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  set y := Real.log n^(1/22:ℝ)
  have e : y^22=Real.log n := by
    simp only [y]; rw [← Real.rpow_natCast,← Real.rpow_mul hl0]; norm_num
  simp only [Function.comp] at h
  rw [e] at h
  have k : Real.log n=Real.log n*Real.exp (-y)*Real.exp y := by
    rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  have := mul_lt_mul_of_pos_right h (Real.exp_pos y)
  linarith

theorem scaled_close {x ℓ R G η : ℝ} (hl : 0<ℓ) (hη : 0<η) (hx0 : 0 ≤ x) (hx : x ≤ 2*ℓ)
    (hxl : |x-ℓ| ≤ η/(2*(|G|+1))) (hR : |R-G| ≤ η/(4*ℓ)) : |x*R-ℓ*G| ≤ η := by
  have e : x*R-ℓ*G=x*(R-G)+(x-ℓ)*G := by ring
  rw [e]
  have h1 : |x*(R-G)| ≤ η/2 := by
    rw [abs_mul,abs_of_nonneg hx0]
    calc x*|R-G| ≤ 2*ℓ*(η/(4*ℓ)) := mul_le_mul hx hR (abs_nonneg _) (by positivity)
      _ = η/2 := by field_simp; ring
  have h2 : |(x-ℓ)*G| ≤ η/2 := by
    rw [abs_mul]
    calc |x-ℓ| *|G| ≤ η/(2*(|G|+1))*(|G|+1) :=
          mul_le_mul hxl (by linarith) (abs_nonneg _) (by positivity)
      _ = η/2 := by field_simp
  exact (abs_add_le _ _).trans (by linarith)

/-- **Corollary 2.3 (`cor:measurement`).** At `t_n=n\log n`, for every `ℓ>0`, the two
conductivities in linear response of the bath and of every cut, multiplied by `ε²n`, converge
to `ℓ G_ℓ(0)` (uniformly over the cut), and `ℓG_ℓ(0)→K=⟨v,A_-^{-1}v⟩>0` as `ℓ→∞`: the iterated
limit of the paper is `K`. -/
theorem measurement_corollary {ℓ : ℝ} (hl : 0<ℓ)
    {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ} {a b : ℝ} (ha : 0<a)
    (hab : ∀ n : ℕ,0<n → a*(n:ℝ) ≤ m n ∧ (m n:ℝ) ≤ b*n) (hε : ∀ n,0 ≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    (∀ η>0,∀ᶠ k : ℕ in atTop,
      let T : ℝ≥0 := k*(Real.log k).toNNReal
      let Pk := preparedLaw k (m k) 1 1 (ε k)
      (|(k:ℝ)*ε k^2*(deriv (meanPhysicalHeat k (m k) 1 1 (ε k) T) 0/(area (m k)*(T:ℝ)))-
          ℓ*zeroWidth one_pos ℓ| ≤ η ∧
        |(k:ℝ)*ε k^2*((∫ z,(recordQ 1 1 (ε k) T (microPath 1 1 (ε k) 0 z))^2 ∂Pk)/(2*area (m k)*(T:ℝ)))-
          ℓ*zeroWidth one_pos ℓ| ≤ η) ∧
      ∀ j : Fin k,
        |(k:ℝ)*ε k^2*(deriv (meanPlaneHeat k (m k) 1 1 (ε k) j T) 0/(area (m k)*(T:ℝ)))-
            ℓ*zeroWidth one_pos ℓ| ≤ η ∧
          |(k:ℝ)*ε k^2*((∫ z,(planeHeat 1 j T (microPath 1 1 (ε k) 0 z))^2 ∂Pk)/(2*area (m k)*(T:ℝ)))-
            ℓ*zeroWidth one_pos ℓ| ≤ η) ∧
    Tendsto (fun ℓ => ℓ*zeroWidth one_pos ℓ) atTop (𝓝 (oddConductivity one_pos)) ∧
    0<oddConductivity (one_pos : (0:ℝ)<1) := by
  have hlo : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨-,hmain,hK,hK0⟩ := main_theorem (β:=1/22) hl (by norm_num) (by norm_num) ha hab hε scale hlo
  refine ⟨fun η hη => ?_,hK,hK0⟩
  set G := zeroWidth one_pos ℓ
  have hη1 : 0<η/(4*ℓ) := by positivity
  have hxl := (scale.sub_const ℓ).abs
  simp only [sub_self,abs_zero] at hxl
  filter_upwards [hmain _ hη1,log_le_window,hxl.eventually (ge_mem_nhds (show (0:ℝ)<η/(2*(|G|+1)) by positivity)),
    scale.eventually (ge_mem_nhds (show ℓ<2*ℓ by linarith))] with k hk hw hx hx2
  have hs0 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hlo' : Real.log k ≤ ((Real.log k).toNNReal:ℝ) := Real.le_coe_toNNReal _
  have hw' : ((Real.log k).toNNReal:ℝ) ≤ Real.exp (Real.log k^(1/22:ℝ)) := by
    rw [Real.coe_toNNReal _ hs0]; exact hw
  obtain ⟨hb,hj⟩ := hk _ hlo' hw'
  have hx0 : 0 ≤ (k:ℝ)*ε k^2 := by positivity
  dsimp only at hb hj ⊢
  refine ⟨⟨scaled_close hl hη hx0 hx2 hx ((le_add_of_nonneg_right (abs_nonneg _)).trans hb),
    scaled_close hl hη hx0 hx2 hx ((le_add_of_nonneg_left (abs_nonneg _)).trans hb)⟩,
    fun j => ⟨scaled_close hl hη hx0 hx2 hx ((le_add_of_nonneg_right (abs_nonneg _)).trans (hj j)),
      scaled_close hl hη hx0 hx2 hx ((le_add_of_nonneg_left (abs_nonneg _)).trans (hj j))⟩⟩

end
end SlabHeat3D
