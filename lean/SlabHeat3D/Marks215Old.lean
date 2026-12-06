import SlabHeat3D.Marks215OldIdentity
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {k d : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm I
local notation "V" => slabVolume n M
local notation "C₂" => Fin 2 → Bool
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable (P Q : RealPoly211)
local notation "F" => board211 P Q (energyDriftMatrix W)ᵀ
local notation "A" => drift214 W ε P Q
local notation "U" => fun t : ℝ => NormedSpace.exp (t • A)
local notation "T" => ComplexSlots J (k+1)

private theorem old_energy215 {h B Z : ℝ} (zp : 0≤Z) (scale : ε^2*R≤B)
    (outer : ∀ t ∈ Icc (0:ℝ) R,outer215 W (U t) h (t+h) Z)
    (σ : Sh) (c : C₂) (e : MarkLayout k d)
    {w : ℝ → ℝ} (cw : Continuous w) {x : ℝ → T} (cx : Continuous x)
    {H : ℝ → ℝ} (hp : ∀ t ∈ Icc (0:ℝ) R,0≤H t)
    (hi : Integrable (fun t => (w t*H t)^2) μ)
    (q : ∀ t ∈ Icc (0:ℝ) R,∀ τ b,size193 τ W (t+h) (skipMark e) b (x t)≤H t) :
    signalMass215 R (oldSignal215 W A h σ c e w x)≤
      (Real.exp (B*‖F‖)^d*Z*Real.sqrt V)^2*(∫ t,(w t*H t)^2 ∂μ) := by
  have vp : 0<Real.sqrt V := Real.sqrt_pos_of_pos slab_volume_pos
  rw [signalMass215,←integral_const_mul]
  apply integral_mono_ae (integrable_finset_sum _ fun v _ =>
    signal_energy_integrable (old_mem215 W A h σ c e cw cx) v) (hi.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have op := flow_op215 (n:=n) (M:=M) p a s P Q ht.1
    ((mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)).trans scale)
  have m := slice_transfer215 W (U t) (mul_nonneg (hp t ht) vp.le) (outer t ht) σ c e (x t)
    (fun τ b => (div_le_iff₀ vp).mp (q t ht τ b))
  have y := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg (U t)) op d)
    (mul_nonneg zp (mul_nonneg (hp t ht) vp.le))
  have z := m.trans (pow_le_pow_left₀ (mul_nonneg (pow_nonneg (norm_nonneg (U t)) _)
    (mul_nonneg zp (mul_nonneg (hp t ht) vp.le))) y 2)
  simp only [cMass,oldSignal215,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,←mul_sum]
  rw [sum_comm]
  refine (mul_le_mul_of_nonneg_left z (sq_nonneg _)).trans_eq ?_
  ring

/-- R24 below (216), both marks old. H can depend on time. The damping
and the entire delayed reading remain inside the same square integral. -/
theorem old_time215 {h B C Z : ℝ} (hr : 0<R) (hc : 0≤C) (bp : 0≤B)
    (zp : 0≤Z) (scale : ε^2*R≤B)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum W W⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (outer : ∀ t ∈ Icc (0:ℝ) R,outer215 W (U t) h (t+h) Z)
    (σ : Sh) (c : C₂) (e : MarkLayout k d)
    {w : ℝ → ℝ} (cw : Continuous w) {x : ℝ → T} (cx : Continuous x)
    {H : ℝ → ℝ} (hp : ∀ t ∈ Icc (0:ℝ) R,0≤H t)
    (hi : Integrable (fun t => (w t*H t)^2) μ)
    (q : ∀ t ∈ Icc (0:ℝ) R,∀ τ b,size193 τ W (t+h) (skipMark e) b (x t)≤H t) :
    size193 σ W h (skipMark (skipMark (skipMark e))) c
      (∫ t,w t • tensor214 (U t) (rawRise W⁻¹ (x t)) ∂μ)≤
        Real.exp (B*‖F‖)^(d+3)*Z*threeCost ν C*Real.sqrt (∫ t,(w t*H t)^2 ∂μ) := by
  have vp : 0<Real.sqrt V := Real.sqrt_pos_of_pos slab_volume_pos
  apply (div_le_iff₀ vp).mpr
  dsimp only
  rw [old_identity215 W A h σ c e cw cx]
  have g := (birth215 p a s P Q hr hc bp scale decay (old_mem215 W A h σ c e cw cx)).plain
  have m := old_energy215 p a s P Q zp scale outer σ c e cw cx hp hi q
  refine g.trans ((mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left m
      (by positivity : 0≤12*(C*(1/ν^2)^2)))) (by positivity)).trans_eq ?_)
  rw [Real.sqrt_mul (by positivity : 0≤12*(C*(1/ν^2)^2)),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity : 0≤Real.exp (B*‖F‖)^d*Z*Real.sqrt V),pow_add,threeCost]
  ac_rfl

end
end SlabHeat3D.EulerSum
