import SlabHeat3D.CrossIntegral
import SlabHeat3D.DampedSwap
import SlabHeat3D.CollisionTestLimit

/-! # M3, Proposition pr:gap: removing the Poisson width

Paper (proof of Proposition pr:gap): "Regularize the delta by the Poisson
kernel. Integration and removal of the Poisson width in norm give a compact
operator."

At width `η` the cross form is `π⁻¹∫_0^∞e^{-ηu}(cross form at time u)du`.
As `η↓0` the left side tends to the `ρ` form and the right side, by the
`(1+u)^{-7/3}` bound, to `π⁻¹⟪g,Kf⟫`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Real ComplexConjugate InnerProductSpace Topology
local notation "H" => Lp ℂ 2 waveLaw

variable {ν : ℝ}

theorem crossSum_cont (p : 0<ν) {h f : SlabWave → ℂ} (hh : Continuous h) (hf : Continuous f) :
    Continuous (crossSum ν h f) := by
  unfold crossSum
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    ((continuous_weight p i).mul (hh.comp (collision_leg_cont i))).mul
      ((continuous_weight p j).mul (hf.comp (collision_leg_cont j)))

/-- The width-`η` cross form in the time representation. -/
theorem width_time (p : 0<ν) {η : ℝ} (hη : 0<η) {h f : SlabWave → ℂ} (hh : Continuous h) (hf : Continuous f) :
    ∫ k,crossSum ν h f k ∂resonanceMeasure ν η=
      (π:ℂ)⁻¹*∫ u in Ioi (0:ℝ),(Real.exp (-η*u):ℂ)*
        ⟪(memLp_wave (Complex.continuous_conj.comp hh)).toLp _,crossTimeOp p u ((memLp_wave hf).toLp _)⟫_ℂ := by
  have c := crossSum_cont p hh hf
  unfold resonanceMeasure
  have hm := (phase_four_cont ν).measurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ (by unfold poissonWidth; fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [← crossTimeOp_form p _ hh hf]
  rw [damped_average_eq (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (phase_four_cont ν) hη,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  have : 0 ≤ poissonWidth η (collisionPhase ν k) := by
    unfold poissonWidth; have := Real.pi_pos; positivity
  dsimp only
  rw [ENNReal.toReal_ofReal this]
  simp only [Complex.real_smul,poissonWidth,resonanceKernel]
  have := Real.pi_pos.ne'
  push_cast
  field_simp

/-- **Removing the width: the `ρ` cross form is the integrated operator.** -/
theorem cross_resonance_form (p : 0<ν) {h f : SlabWave → ℂ} (hh : Continuous h) (hf : Continuous f) :
    ∫ k,crossSum ν h f k ∂(regularResonance ν p : Measure FreeWaves)=
      (π:ℂ)⁻¹*⟪(memLp_wave (Complex.continuous_conj.comp hh)).toLp _,crossIntOp p ((memLp_wave hf).toLp _)⟫_ℂ := by
  set G := (memLp_wave (Complex.continuous_conj.comp hh)).toLp _
  set F := (memLp_wave hf).toLp f
  have c := crossSum_cont p hh hf
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have L1 := collision_test_limit p (crossSum ν h f) (M:=M) (fun k => hM k (mem_univ k))
    (fun k _ => c.continuousAt)
  -- the time side
  obtain ⟨C,cp,hC⟩ := crossTimeOp_norm p
  set T : ℝ → ℂ := fun u => ⟪G,crossTimeOp p u F⟫_ℂ
  have Tc : Continuous T := continuous_const.inner ((crossTimeOp_continuous p).clm_apply continuous_const)
  have g : IntegrableOn (fun u : ℝ => C*(1+u)^(-(7:ℝ)/3)*(‖G‖*‖F‖)) (Ioi 0) := by
    have := integrableOn_add_rpow_Ioi_of_lt (a:=-(7:ℝ)/3) (c:=0) (m:=1) (by norm_num) (by norm_num)
    have e : (fun u : ℝ => C*(1+u)^(-(7:ℝ)/3)*(‖G‖*‖F‖))=fun u => C*(u+1)^(-(7:ℝ)/3)*(‖G‖*‖F‖) := by
      funext u; rw [add_comm]
    rw [e]; exact (this.const_mul C).mul_const _
  have L2 : Tendsto (fun η => ∫ u in Ioi (0:ℝ),(Real.exp (-η*u):ℂ)*T u) (𝓝[>] 0)
      (𝓝 (∫ u in Ioi (0:ℝ),T u)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ g ?_
    · exact Eventually.of_forall fun η => ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul Tc).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η hη
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      have e1 : Real.exp (-η*u) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : (0:ℝ)<η := hη; have : (0:ℝ)<u := hu; nlinarith)
      have e2 : ‖T u‖ ≤ C*(1+u)^(-(7:ℝ)/3)*(‖G‖*‖F‖) := by
        refine (norm_inner_le_norm _ _).trans ?_
        have := (crossTimeOp p u).le_opNorm F
        have b := hC u (le_of_lt hu)
        calc ‖G‖*‖crossTimeOp p u F‖ ≤ ‖G‖*(C*(1+u)^(-(7:ℝ)/3)*‖F‖) :=
              mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right b (norm_nonneg _)))
                (norm_nonneg _)
          _ = _ := by ring
      calc Real.exp (-η*u)*‖T u‖ ≤ 1*‖T u‖ := mul_le_mul_of_nonneg_right e1 (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact e2
    · refine Eventually.of_forall fun u => ?_
      have : Tendsto (fun η : ℝ => (Real.exp (-η*u):ℂ)*T u) (𝓝 0) (𝓝 ((Real.exp (-0*u):ℂ)*T u)) :=
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_id.neg.mul continuous_const))).mul continuous_const).tendsto 0
      simp only [neg_zero,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
  have ev : (fun η => ∫ k,crossSum ν h f k ∂resonanceMeasure ν η) =ᶠ[𝓝[>] 0]
      fun η => (π:ℂ)⁻¹*∫ u in Ioi (0:ℝ),(Real.exp (-η*u):ℂ)*T u := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact width_time p hη hh hf
  have L3 := (L2.const_mul ((π:ℂ)⁻¹)).congr' ev.symm
  rw [tendsto_nhds_unique L1 L3,crossIntOp_inner]

/-- **The cross collision form is `(9/16)⟪g,Kf⟫` with `K` compact.** -/
theorem cross_collision_operator (p : 0<ν) {h f : SlabWave → ℂ} (hh : Continuous h) (hf : Continuous f) :
    crossCollisionForm ν p h f=
      ⟪(memLp_wave (Complex.continuous_conj.comp hh)).toLp _,((9/16:ℂ)•crossIntOp p) ((memLp_wave hf).toLp _)⟫_ℂ := by
  have e := cross_resonance_form p hh hf
  unfold crossSum at e
  rw [crossCollisionForm,e,ContinuousLinearMap.smul_apply,inner_smul_right]
  have := Real.pi_pos.ne'
  field_simp

end
end SlabHeat3D
