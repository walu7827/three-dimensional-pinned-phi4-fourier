import SlabHeat3D.CrossPairOp

/-! # M3, Proposition pr:gap: the time-integrated cross operator

Paper (proof of Proposition pr:gap): "For each cross term at fixed time …
its operator norm is bounded by `C(1+|t|)^{-7/3}`, which is integrable.
Integration and removal of the Poisson width in norm give a compact
operator."

`crossTimeOp u` is the fixed-time operator of all twelve cross pairs, and
`crossIntOp` its time integral over `(0,∞)` in operator norm.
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

/-- The cross integrand `Σ_{i≠j}(w_ih_i)(w_jf_j)`. -/
def crossSum (ν : ℝ) (h f : SlabWave → ℂ) (k : FreeWaves) : ℂ :=
  ∑ i,∑ j ∈ univ.erase i,(bareCollisionWeight ν i k*h (collisionWaves k i))*
    (bareCollisionWeight ν j k*f (collisionWaves k j))

/-- The pair coefficient. -/
def pairCoef (i j : Fin 4) : ℂ := ((waveSign (collisionSigns i)*waveSign (collisionSigns j)/2:ℝ):ℂ)

/-- **The fixed-time cross operator.** -/
def crossTimeOp (p : 0<ν) (u : ℝ) : H →L[ℂ] H :=
  ∑ i,∑ j ∈ univ.erase i,pairCoef i j•(pairOpU p u true i j+pairOpU p u false i j)

theorem pairLegs_prod_cont (p : 0<ν) (u : ℝ) (σ : Bool) (i j : Fin 4) {h f : SlabWave → ℂ}
    (hh : Continuous h) (hf : Continuous f) :
    Continuous (fun k : FreeWaves => ∏ l,pairLegs ν u σ i j h f l (collisionWaves k l)) :=
  continuous_finset_prod _ fun l _ => (pairLegs_cont p u σ i j hh hf l).comp (collision_leg_cont l)

theorem pair_term_form (p : 0<ν) (u : ℝ) {i j : Fin 4} (hij : i ≠ j) {h f : SlabWave → ℂ}
    (hh : Continuous h) (hf : Continuous f) :
    ∫ k,(Real.cos (u*collisionPhase ν k):ℂ)*((bareCollisionWeight ν i k*h (collisionWaves k i))*
      (bareCollisionWeight ν j k*f (collisionWaves k j))) ∂freeLaw=
      ⟪(memLp_wave (Complex.continuous_conj.comp hh)).toLp _,
        (pairCoef i j•(pairOpU p u true i j+pairOpU p u false i j)) ((memLp_wave hf).toLp _)⟫_ℂ := by
  have int (σ : Bool) := (pairLegs_prod_cont p u σ i j hh hf).integrable_of_hasCompactSupport
    (μ:=freeLaw) (HasCompactSupport.of_compactSpace _)
  simp_rw [pair_point p u hij h f,Fintype.sum_bool]
  rw [integral_const_mul,integral_add (int true) (int false),pairOpU_form p u true hij hh hf,
    pairOpU_form p u false hij hh hf]
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,inner_smul_right,inner_add_right]
  rfl

theorem cross_term_cont (p : 0<ν) (u : ℝ) (i j : Fin 4) {h f : SlabWave → ℂ}
    (hh : Continuous h) (hf : Continuous f) :
    Continuous (fun k => (Real.cos (u*collisionPhase ν k):ℂ)*((bareCollisionWeight ν i k*h (collisionWaves k i))*
      (bareCollisionWeight ν j k*f (collisionWaves k j)))) :=
  (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul (phase_four_cont ν)))).mul
    (((continuous_weight p i).mul (hh.comp (collision_leg_cont i))).mul
      ((continuous_weight p j).mul (hf.comp (collision_leg_cont j))))

/-- **The fixed-time cross form is the form of `crossTimeOp`.** -/
theorem crossTimeOp_form (p : 0<ν) (u : ℝ) {h f : SlabWave → ℂ} (hh : Continuous h) (hf : Continuous f) :
    ∫ k,(Real.cos (u*collisionPhase ν k):ℂ)*crossSum ν h f k ∂freeLaw=
      ⟪(memLp_wave (Complex.continuous_conj.comp hh)).toLp _,crossTimeOp p u ((memLp_wave hf).toLp _)⟫_ℂ := by
  have int (i j : Fin 4) := (cross_term_cont p u i j hh hf).integrable_of_hasCompactSupport
    (μ:=freeLaw) (HasCompactSupport.of_compactSpace _)
  unfold crossSum crossTimeOp
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => int i j]
  simp only [ContinuousLinearMap.sum_apply,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => int i j]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact pair_term_form p u (Finset.ne_of_mem_erase hj).symm hh hf

theorem pairCoef_norm (i j : Fin 4) : ‖pairCoef i j‖=1/2 := by
  have ws (b : Bool) : |waveSign b|=1 := by cases b <;> simp [waveSign]
  rw [pairCoef,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,ws,ws]; norm_num

/-- **The fixed-time cross operator decays like `(1+u)^{-7/3}`.** -/
theorem crossTimeOp_norm (p : 0<ν) : ∃ C : ℝ,0<C ∧ ∀ u : ℝ,0≤u → ‖crossTimeOp p u‖ ≤ C*(1+u)^(-(7:ℝ)/3) := by
  obtain ⟨C,cp,hC⟩ := pairOpU_norm p
  refine ⟨12*C,by positivity,fun u hu => ?_⟩
  have term (i j : Fin 4) : ‖pairCoef i j•(pairOpU p u true i j+pairOpU p u false i j)‖ ≤ C*(1+u)^(-(7:ℝ)/3) := by
    rw [norm_smul,pairCoef_norm]
    have := norm_add_le (pairOpU p u true i j) (pairOpU p u false i j)
    have a := hC u hu true i j; have b := hC u hu false i j
    nlinarith
  unfold crossTimeOp
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => term i j)).trans ?_
  simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  norm_num; ring_nf; rfl

theorem crossTimeOp_compact (p : 0<ν) (u : ℝ) : IsCompactOperator (crossTimeOp p u) := by
  let S : Submodule ℂ (H →L[ℂ] H) :=
    { carrier := {T | IsCompactOperator T}
      add_mem' := fun ha hb => ha.add hb
      zero_mem' := isCompactOperator_zero
      smul_mem' := fun c _ ha => ha.smul c }
  change crossTimeOp p u ∈ S
  unfold crossTimeOp
  exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _
    (S.add_mem (pairOpU_compact p u true i j) (pairOpU_compact p u false i j))

theorem crossTimeOp_continuous (p : 0<ν) : Continuous (fun u => crossTimeOp p u) := by
  unfold crossTimeOp
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    continuous_const.smul ((pairOpU_continuous p true i j).add (pairOpU_continuous p false i j))

theorem crossTimeOp_integrable (p : 0<ν) :
    IntegrableOn (fun u => crossTimeOp p u) (Ioi 0) := by
  obtain ⟨C,cp,hC⟩ := crossTimeOp_norm p
  have g : IntegrableOn (fun u : ℝ => C*(1+u)^(-(7:ℝ)/3)) (Ioi 0) := by
    have := integrableOn_add_rpow_Ioi_of_lt (a:=-(7:ℝ)/3) (c:=0) (m:=1) (by norm_num) (by norm_num)
    have e : (fun u : ℝ => C*(1+u)^(-(7:ℝ)/3))=fun u => C*(u+1)^(-(7:ℝ)/3) := by
      funext u; rw [add_comm]
    rw [e]; exact this.const_mul C
  refine g.mono' (crossTimeOp_continuous p).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact hC u (le_of_lt hu)

/-- **The time-integrated cross operator.** -/
def crossIntOp (p : 0<ν) : H →L[ℂ] H := ∫ u in Ioi 0,crossTimeOp p u

/-- **The time-integrated cross operator is compact.** -/
theorem crossIntOp_compact (p : 0<ν) : IsCompactOperator (crossIntOp p) :=
  integral_isCompactOperator (Eventually.of_forall fun u => crossTimeOp_compact p u) (crossTimeOp_integrable p)

theorem crossIntOp_inner (p : 0<ν) (g f : H) :
    ⟪g,crossIntOp p f⟫_ℂ=∫ u in Ioi 0,⟪g,crossTimeOp p u f⟫_ℂ := by
  unfold crossIntOp
  rw [ContinuousLinearMap.integral_apply (crossTimeOp_integrable p),integral_inner]
  exact (crossTimeOp_integrable p).apply_continuousLinearMap f

end
end SlabHeat3D
