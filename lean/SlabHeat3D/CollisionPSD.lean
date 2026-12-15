import SlabHeat3D.BareCollisionOperator
import SlabHeat3D.RegularResonance
import SlabHeat3D.ResonanceDensity

/-! # M3, Proposition pr:gap: the collision operator is positive semidefinite

Paper (Proposition pr:gap): "The form defines a bounded positive
semidefinite operator". The quadratic form (eq:form) is
`⟨f,𝒜f⟩=(9π/16)∫|Σ_iη_iΩ_if(k^{(i)})|²/∏_iΩ_i² δ_reg(Φ)`, an integral of a
nonnegative function: the difference of a conjugate is the conjugate of
the difference, since signs and frequencies are real.
-/

namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Real Topology NNReal ENNReal ComplexConjugate BoundedContinuousFunction

open scoped InnerProductSpace
local notation "H" => Lp ℂ 2 waveLaw

variable {ν : ℝ}

theorem collisionDifference_conj (ν : ℝ) (f : SlabWave → ℂ) (k : FreeWaves) :
    collisionDifference ν (fun w => conj (f w)) k=conj (collisionDifference ν f k) := by
  unfold collisionDifference
  simp only [map_sum,map_mul,Complex.conj_ofReal]

/-- The real density of the collision quadratic form. -/
def collisionDensity (ν : ℝ) (f : SlabWave → ℂ) (k : FreeWaves) : ℝ :=
  ‖collisionDifference ν f k‖^2/∏ i,bareFrequency ν (0,collisionWaves k i)^2

theorem collisionDensity_nonneg (ν : ℝ) (f : SlabWave → ℂ) (k : FreeWaves) : 0 ≤ collisionDensity ν f k := by
  unfold collisionDensity
  exact div_nonneg (by positivity) (prod_nonneg fun i _ => sq_nonneg _)

/-- **`𝒜` is positive semidefinite**: `⟨f,𝒜f⟩=(9π/16)∫|D_f|²/∏Ω²dρ ≥ 0`. -/
theorem bare_collision_form_nonneg (p : 0<ν) (f : H) :
    ⟪f,bareCollisionOperator ν p f⟫_ℂ=((9*π/16*∫ k,collisionDensity ν f k
      ∂(regularResonance ν p : Measure FreeWaves) : ℝ) : ℂ) ∧
      0 ≤ 9*π/16*∫ k,collisionDensity ν f k ∂(regularResonance ν p : Measure FreeWaves) := by
  set g : SlabWave → ℂ := ⇑f
  have v : MemLp g 2 waveLaw := Lp.memLp f
  have hf : v.toLp g=f := Lp.toLp_coeFn f v
  have u : MemLp (fun k => conj (g k)) 2 waveLaw := v.star
  have e := bare_operator_form p u v
  rw [hf] at e
  have inner : ⟪f,bareCollisionOperator ν p f⟫_ℂ=∫ k,conj (g k)*(bareCollisionOperator ν p f) k ∂waveLaw := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards with k
    rw [RCLike.inner_apply]; exact mul_comm _ _
  refine ⟨?_,mul_nonneg (by positivity) (integral_nonneg fun k => collisionDensity_nonneg ν g k)⟩
  rw [inner,e]
  unfold regularCollisionForm
  have pt (k : FreeWaves) : collisionDifference ν (fun w => conj (g w)) k*collisionDifference ν g k/
      (∏ i,(bareFrequency ν (0,collisionWaves k i):ℂ)^2)=((collisionDensity ν g k : ℝ) : ℂ) := by
    rw [collisionDifference_conj]
    unfold collisionDensity
    push_cast
    rw [← Complex.mul_conj',mul_comm]
  simp_rw [pt]
  rw [integral_complex_ofReal]
  push_cast
  ring

/-! ### The two invariants annul the form -/

theorem poisson_phase_le {η a : ℝ} (hη : 0<η) : min 1 |a| *poissonWidth η a ≤ 1/π := by
  unfold poissonWidth
  have hp := Real.pi_pos
  have m1 : min 1 |a| ≤ |a| := min_le_right _ _
  have m0 : 0 ≤ min 1 |a| := le_min zero_le_one (abs_nonneg _)
  have d : 0<π*(η^2+a^2) := by positivity
  rw [mul_div_assoc',div_le_div_iff₀ d hp]
  have : |a| *η ≤ η^2+a^2 := by
    have := sq_abs a; nlinarith [sq_nonneg (|a|-η),abs_nonneg a]
  calc min 1 |a| *η*π ≤ |a| *η*π := by gcongr
    _ ≤ (η^2+a^2)*π := by gcongr
    _ = 1*(π*(η^2+a^2)) := by ring

theorem poisson_phase_tendsto (a : ℝ) :
    Tendsto (fun η => min 1 |a| *poissonWidth η a) (𝓝[>] 0) (𝓝 0) := by
  by_cases h : a=0
  · subst h; simp
  · have c : Continuous (fun η : ℝ => min 1 |a| *poissonWidth η a) := by
      unfold poissonWidth
      refine continuous_const.mul (Continuous.div continuous_id (by continuity) fun η => ?_)
      have := Real.pi_pos; have : 0<a^2 := by positivity
      positivity
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    simpa [poissonWidth] using this

/-- **The regular resonance measure lives on `Φ=0`.** -/
theorem resonance_phase_zero (p : 0<ν) :
    ∀ᵐ k ∂(regularResonance ν p : Measure FreeWaves),collisionPhase ν k=0 := by
  let g : FreeWaves →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun k => min 1 |collisionPhase ν k|,continuous_const.min (phase_four_cont ν).abs⟩ 2 (by
      intro x y
      simp only [ContinuousMap.coe_mk,Real.dist_eq]
      have := abs_nonneg (collisionPhase ν x); have := abs_nonneg (collisionPhase ν y)
      have a1 : min 1 |collisionPhase ν x| ≤ 1 := min_le_left _ _
      have a2 : min 1 |collisionPhase ν y| ≤ 1 := min_le_left _ _
      have b1 : 0 ≤ min 1 |collisionPhase ν x| := le_min zero_le_one (abs_nonneg _)
      have b2 : 0 ≤ min 1 |collisionPhase ν y| := le_min zero_le_one (abs_nonneg _)
      rw [abs_le]; constructor <;> linarith)
  have T := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 (tendsto_regular_resonance p)) g
  have L : Tendsto (fun η => ∫ k,g k ∂(finiteResonance ν p η : Measure FreeWaves)) (𝓝[>] 0) (𝓝 0) := by
    have ev : ∀ᶠ η in 𝓝[>] (0:ℝ),(∫ k,g k ∂(finiteResonance ν p η : Measure FreeWaves))=
        ∫ k,min 1 |collisionPhase ν k| *poissonWidth η (collisionPhase ν k) ∂freeLaw := by
      filter_upwards [self_mem_nhdsWithin] with η hη
      change (∫ k,g k ∂resonanceMeasure ν η)=_
      unfold resonanceMeasure
      have hm := (phase_four_cont ν).measurable
      rw [integral_withDensity_eq_integral_toReal_smul₀ (by unfold poissonWidth; fun_prop)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      have : 0 ≤ poissonWidth η (collisionPhase ν k) := by
        unfold poissonWidth; have := Real.pi_pos; have : (0:ℝ)<η := hη; positivity
      simp only [ENNReal.toReal_ofReal this,smul_eq_mul,g,BoundedContinuousFunction.mkOfBound_coe,
        ContinuousMap.coe_mk]
      ring
    refine Tendsto.congr' (EventuallyEq.symm ev) ?_
    have := tendsto_integral_filter_of_dominated_convergence (μ:=freeLaw) (l:=𝓝[>] (0:ℝ))
      (F:=fun η k => min 1 |collisionPhase ν k| *poissonWidth η (collisionPhase ν k)) (f:=fun _ => 0)
      (fun _ => 1/π) ?_ ?_ (integrable_const _) ?_
    · simpa using this
    · exact Eventually.of_forall fun η => Measurable.aestronglyMeasurable (by
        have hm := (phase_four_cont ν).measurable; unfold poissonWidth; fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with η hη
      refine Eventually.of_forall fun k => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (by
        unfold poissonWidth; have := Real.pi_pos; have : (0:ℝ)<η := hη
        exact mul_nonneg (le_min zero_le_one (abs_nonneg _)) (by positivity))]
      exact poisson_phase_le hη
    · exact Eventually.of_forall fun k => poisson_phase_tendsto _
  have z : (∫ k,g k ∂(regularResonance ν p : Measure FreeWaves))=0 := tendsto_nhds_unique T L
  have nn : 0 ≤ᵐ[(regularResonance ν p : Measure FreeWaves)] (fun k => g k) :=
    Eventually.of_forall fun k => by
      simp only [Pi.zero_apply,g,BoundedContinuousFunction.mkOfBound_coe,ContinuousMap.coe_mk]
      exact le_min zero_le_one (abs_nonneg _)
  have := (integral_eq_zero_iff_of_nonneg_ae nn (g.integrable _)).1 z
  filter_upwards [this] with k hk
  simp only [Pi.zero_apply,g,BoundedContinuousFunction.mkOfBound_coe,ContinuousMap.coe_mk] at hk
  rcases min_eq_iff.1 hk with h|h
  · exact absurd h.1 one_ne_zero
  · exact abs_eq_zero.1 h.1

/-- **If the collision difference of `f` vanishes on the resonance, `𝒜f=0`.** -/
theorem collision_null_of (p : 0<ν) {f : SlabWave → ℂ} (v : MemLp f 2 waveLaw)
    (h : ∀ᵐ k ∂(regularResonance ν p : Measure FreeWaves),collisionDifference ν f k=0) :
    bareCollisionOperator ν p (v.toLp f)=0 := by
  refine ext_inner_left ℂ fun y => ?_
  rw [inner_zero_right]
  have u : MemLp (fun k => conj (y k)) 2 waveLaw := (Lp.memLp y).star
  have e := bare_operator_form p u v
  have inner : ⟪y,bareCollisionOperator ν p (v.toLp f)⟫_ℂ=
      ∫ k,conj (y k)*(bareCollisionOperator ν p (v.toLp f)) k ∂waveLaw := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards with k
    rw [RCLike.inner_apply]; exact mul_comm _ _
  rw [inner,e]
  unfold regularCollisionForm
  rw [integral_eq_zero_of_ae (by filter_upwards [h] with k hk; simp [hk]),mul_zero]

theorem collisionDifference_one (ν : ℝ) (k : FreeWaves) :
    collisionDifference ν (fun _ => (1:ℂ)) k=(collisionPhase ν k : ℂ) := by
  unfold collisionDifference collisionPhase
  push_cast; simp

theorem collisionDifference_inv (p : 0<ν) (k : FreeWaves) :
    collisionDifference ν (fun w => ((bareFrequency ν (0,w))⁻¹ : ℂ)) k=0 := by
  unfold collisionDifference
  have e (i : Fin 4) : (waveSign (collisionSigns i):ℂ)*bareFrequency ν (0,collisionWaves k i)*
      ((bareFrequency ν (0,collisionWaves k i))⁻¹ : ℂ)=waveSign (collisionSigns i) := by
    have := (bare_frequency_pos p (0,collisionWaves k i)).ne'
    have h2 : (bareFrequency ν (0,collisionWaves k i) : ℂ) ≠ 0 := by exact_mod_cast this
    rw [mul_assoc,mul_inv_cancel₀ h2,mul_one]
  simp only [e]
  simp [Fin.sum_univ_four,collisionSigns,waveSign]

/-- **Both invariants `χ₁=1`, `χ₂=Ω^{-1}` annul the form.** -/
theorem collision_null_one (p : 0<ν) (v : MemLp (fun _ : SlabWave => (1:ℂ)) 2 waveLaw) :
    bareCollisionOperator ν p (v.toLp _)=0 :=
  collision_null_of p v (by
    filter_upwards [resonance_phase_zero p] with k hk
    rw [collisionDifference_one,hk,Complex.ofReal_zero])

theorem collision_null_inv (p : 0<ν)
    (v : MemLp (fun w : SlabWave => ((bareFrequency ν (0,w))⁻¹ : ℂ)) 2 waveLaw) :
    bareCollisionOperator ν p (v.toLp _)=0 :=
  collision_null_of p v (Eventually.of_forall fun k => collisionDifference_inv p k)

end
end SlabHeat3D
