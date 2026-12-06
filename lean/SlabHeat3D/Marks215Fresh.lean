import SlabHeat3D.Marks215Read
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
local notation "O" => fun t : ℝ => NormedSpace.exp ((ε^2*t) • F)
local notation "T" => ComplexSlots J (k+1)

/-- Keep a free new leg in the harmonic estimate (177), then apply the
two outer offset sums. The decay is evaluated at t+h. -/
theorem fresh_point215 {t h B C Z D : ℝ} (ht : 0≤t) (hp : 0≤h) (hc : 0<C)
    (zp : 0≤Z) (scale : ε^2*t≤B)
    (decay : ∀ r ∈ Icc (0:ℝ) (t+h),positionMaximum W W⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    (outer : outer215 W (O t) h h Z)
    (e : MarkLayout (k+3) (k+1)) (hit : touchesNew e) (x : T) (size : layerSize x≤D)
    (σ : Sh) (c : C₂) :
    size193 σ W h e c (tensor214 (U t) (rawRise W⁻¹ x))≤
      Real.exp (B*‖F‖)^(k+1)*(Z*(markDecay (t+h)*(freshCost ν 1 C*D))) := by
  have vp : 0<Real.sqrt V := Real.sqrt_pos_of_pos slab_volume_pos
  have dp := (layer_size_nonneg _).trans size
  have mp := mark_decay_pos (add_nonneg ht hp)
  have fp := fresh_cost_pos (ν:=ν) zero_le_one hc
  let H := markDecay (t+h)*(freshCost ν 1 C*D)
  have hh : 0≤H := by unfold H; positivity
  let y := tensor214 (propMatrix192 W t) (rawRise W⁻¹ x)
  have q (τ : Sh) (b : C₂) : cLength (read193 τ W h e b y)≤H*Real.sqrt V := by
    have g := new_length193 p zero_le_one a s τ ht hp le_rfl hc decay
      (complexMomentumSlice x) e hit b
    refine g.trans ?_
    unfold H
    rw [mul_assoc,mul_assoc (freshCost ..)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt (slice_mass_le x)).trans ((div_le_iff₀ vp).mp size)) fp.le) mp.le
  apply (div_le_iff₀ vp).mpr
  rw [outside_flow215 p a s P Q,tensor_mul215,mul_assoc,mul_assoc Z]
  exact (outer.full e y (mul_nonneg hh vp.le) q σ c).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg (O t)) (outside_norm215 p a s P Q ht scale) _)
      (mul_nonneg zp (mul_nonneg hh vp.le)))

/-- The absolute time integral is used only when a mark hits a new leg.
Keep the weight inside for later fixed-level truncation. -/
theorem fresh_time215 {h B C Z D : ℝ} (hp : 0≤h) (hc : 0<C) (zp : 0≤Z)
    (scale : ε^2*R≤B)
    (decay : ∀ r ∈ Icc (0:ℝ) (R+h),positionMaximum W W⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    (outer : ∀ t ∈ Icc (0:ℝ) R,outer215 W (O t) h h Z)
    (e : MarkLayout (k+3) (k+1)) (hit : touchesNew e)
    {w : ℝ → ℝ} (cw : Continuous w) {x : ℝ → T} (cx : Continuous x)
    (size : ∀ t ∈ Icc (0:ℝ) R,layerSize (x t)≤D) (σ : Sh) (c : C₂) :
    size193 σ W h e c (∫ t,w t • tensor214 (U t) (rawRise W⁻¹ (x t)) ∂μ)≤
      (∫ t,|w t| *markDecay (t+h) ∂μ)*
        (Real.exp (B*‖F‖)^(k+1)*Z*freshCost ν 1 C*D) := by
  rw [←integral_mul_const]
  apply read_lone215 W h σ c e (tensor_cont215 A (raw_cont215 W⁻¹ cx)) cw
    (((cw.abs.continuousOn.mul (delay193_cont hp)).integrableOn_compact isCompact_Icc).mul_const _)
  intro t ht
  have q := fresh_point215 p a s P Q ht.1 hp hc zp
    ((mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)).trans scale)
    (fun r hr => decay r ⟨hr.1,hr.2.trans (add_le_add_left ht.2 _)⟩)
    (outer t ht) e hit (x t) (size t ht) σ c
  exact (mul_le_mul_of_nonneg_left q (abs_nonneg _)).trans_eq (by simp only [Pi.mul_apply]; ac_rfl)

end
end SlabHeat3D.EulerSum
