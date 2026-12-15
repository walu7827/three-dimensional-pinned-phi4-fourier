import SlabHeat3D.CollisionDecomp
import SlabHeat3D.CompactGap
import SlabHeat3D.CollisionPSD
import SlabHeat3D.BareFormBound
import SlabHeat3D.Pos208Minimum

/-! # M3, Proposition pr:gap: the gap from the null space

Paper (proof of Proposition pr:gap): "The diagonal terms now give a
continuous multiplier `m`. It is strictly positive. … Compactness gives
`inf m>0`. … If the form vanishes, `f♯₀+f♯₁=f♯₂+f♯₃` almost everywhere on
the regular surface … The compact perturbation description gives the gap."
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Real ComplexConjugate InnerProductSpace
local notation "H" => Lp ℂ 2 waveLaw

variable {ν : ℝ}

/-- **`m=2λ` is coercive.** -/
theorem lossMul_coercive (p : 0<ν) : ∃ c : ℝ,0<c ∧ ∀ f : H,c*‖f‖^2 ≤ RCLike.re ⟪lossMul p f,f⟫_ℂ := by
  obtain ⟨x,hx,hm⟩ := EulerSum.minimum_loss208 (ν:=ν) p
  refine ⟨2*EulerSum.loss208 ν x,by positivity,fun f => ?_⟩
  have e1 : RCLike.re ⟪lossMul p f,f⟫_ℂ=∫ k,2*EulerSum.loss208 ν k*‖f k‖^2 ∂waveLaw := by
    rw [L2.inner_def,← integral_re (L2.integrable_inner _ _)]
    apply integral_congr_ae
    filter_upwards [waveMul_ae (two_loss_cont p) f] with k e
    rw [lossMul,e,RCLike.inner_apply]
    have : (starRingEnd ℂ) (2*(EulerSum.loss208 ν k:ℂ)*f k)*f k=
        ((2*EulerSum.loss208 ν k*‖f k‖^2:ℝ):ℂ) := by
      rw [map_mul,map_mul,Complex.conj_ofReal,mul_assoc,Complex.conj_mul',map_ofNat]; push_cast; ring
    rw [mul_comm (f k),this]; rfl
  have e2 : ‖f‖^2=∫ k,‖f k‖^2 ∂waveLaw := by
    rw [← @inner_self_eq_norm_sq ℂ,L2.inner_def,← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [inner_self_eq_norm_sq]
  rw [e1,e2,← integral_const_mul]
  have int : Integrable (fun k => ‖f k‖^2) waveLaw := by
    have := (Lp.memLp f).integrable_norm_pow (p:=2) (by norm_num)
    simpa using this
  refine integral_mono (int.const_mul _) ?_ fun k => ?_
  · have cl : Continuous (fun k => 2*EulerSum.loss208 ν k) := continuous_const.mul (EulerSum.loss_cont208 p)
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cl.continuousOn
    exact int.bdd_mul (c:=C) cl.aestronglyMeasurable (Eventually.of_forall fun k => hC k (mem_univ k))
  · exact mul_le_mul_of_nonneg_right (by linarith [hm k]) (sq_nonneg _)

/-- **A null vector annuls the collision difference `ρ`-a.e.** -/
theorem null_difference (p : 0<ν) {f : H} (hf : bareCollisionOperator ν p f=0) :
    ∀ᵐ k ∂(regularResonance ν p : Measure FreeWaves),collisionDifference ν f k=0 := by
  obtain ⟨e,_⟩ := bare_collision_form_nonneg p f
  rw [hf,inner_zero_right] at e
  have z : ∫ k,collisionDensity ν f k ∂(regularResonance ν p : Measure FreeWaves)=0 := by
    have := congrArg Complex.re e
    simp only [Complex.zero_re,Complex.ofReal_re] at this
    have pi := Real.pi_pos
    nlinarith [this]
  obtain ⟨C,_,hC⟩ := bare_collision_slot_l2 p
  obtain ⟨w,_⟩ := hC f (Lp.memLp f)
  have int : Integrable (collisionDensity ν f) (regularResonance ν p : Measure FreeWaves) := by
    have := w.integrable_norm_pow (p:=2) (by norm_num)
    refine this.congr (Eventually.of_forall fun k => ?_)
    dsimp only
    unfold collisionDensity
    have e : bareCollisionSlot ν f k=collisionDifference ν f k/
        (∏ i,(bareFrequency ν (0,collisionWaves k i):ℂ)) := by
      rw [bareCollisionSlot,collisionDifference,Finset.sum_div]
      exact sum_congr rfl fun i _ => by rw [bareCollisionWeight]; ring
    rw [e,norm_div,div_pow,← Complex.ofReal_prod,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Finset.prod_pow]
  have ae := (integral_eq_zero_iff_of_nonneg (fun k => collisionDensity_nonneg ν f k) int).1 z
  filter_upwards [ae] with k hk
  have d : 0<∏ i,bareFrequency ν (0,collisionWaves k i)^2 :=
    prod_pos fun i _ => pow_pos (bare_frequency_pos p _) 2
  have : ‖collisionDifference ν f k‖^2=0 := by
    have := hk; simp only [Pi.zero_apply,collisionDensity] at this
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · exact absurd h d.ne'
  exact norm_eq_zero.1 (pow_eq_zero_iff (n:=2) (by norm_num) |>.1 this)

/-- **pr:gap from the null-space inclusion.** If every null vector of
`𝒜` lies in a closed subspace `N`, then `𝒜` has a positive lower bound on
`Nᗮ`. -/
theorem collision_gap_of_null (p : 0<ν) (N : Submodule ℂ H)
    (hker : ∀ f,bareCollisionOperator ν p f=0 → f ∈ N) :
    ∃ δ,0<δ ∧ ∀ f ∈ Nᗮ,δ*‖f‖^2 ≤ RCLike.re ⟪bareCollisionOperator ν p f,f⟫_ℂ := by
  obtain ⟨c,hc,hM⟩ := lossMul_coercive p
  exact gap_of_compact_perturbation (bare_collision_isPositive p) (collision_decomp p) hc hM
    (collision_compact_part p) N hker

end
end SlabHeat3D
