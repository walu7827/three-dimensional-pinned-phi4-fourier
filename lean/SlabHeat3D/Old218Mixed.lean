import SlabHeat3D.Old218Window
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
local notation "Mat" => Matrix I I ℝ
variable {k d : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm I
local notation "X" => ComplexSlots J k
local notation "V" => slabVolume n M
local notation "C₂" => Fin 2 → Bool
variable {R : ℝ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable (P Q : RealPoly211)
local notation "F" => board211 P Q (energyDriftMatrix W)ᵀ
local notation "A" => drift214 W ε P Q
local notation "U" => fun t : ℝ => NormedSpace.exp (t • A)
local notation "O" => fun t : ℝ => NormedSpace.exp ((ε^2*t) • F)
local notation "T" => ComplexSlots J (k+1)

/-- At a fixed microscopic time, move the extra exponential to the
outside. The finite-distance estimate (192) can then read the old
leg and the momentum at the preceding rise together. -/
theorem mixed_point218 {t b Z L₀ H : ℝ} (ht : 0≤t) (bp : 0≤b) (zp : 0≤Z)
    (op : ‖F‖≤L₀) (scale : ε^2*t≤b) (outer : outer215 W (O t) 0 0 Z)
    (e : MarkLayout (k+3) (k+1)) (x : T) (hp : 0≤H)
    (q : ∀ τ d,size193 τ W 0 e d (propagateSlots W t (rawRise W⁻¹ x))≤H)
    (σ : Sh) (c : C₂) :
    size193 σ W 0 e c (tensor214 (U t) (rawRise W⁻¹ x))≤Real.exp (b*L₀)^(k+1)*Z*H := by
  have vp : 0<Real.sqrt V := Real.sqrt_pos_of_pos slab_volume_pos
  have le := pow_le_pow_left₀ (norm_nonneg (O t))
    ((outside_norm215 p a s P Q ht scale).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left op bp))) (k+1)
  rw [size193,div_le_iff₀ vp,outside_flow215 p a s P Q,tensor_mul215]
  simp only [mul_assoc]
  refine (outer.full e _ (mul_nonneg hp vp.le)
    (fun τ d => (div_le_iff₀ vp).mp (q τ d)) σ c).trans ?_
  exact mul_le_mul_of_nonneg_right le (by positivity)

theorem size_curve218 (B : Mat) (e : MarkLayout k d) (σ : Sh) (c : C₂)
    {x : ℝ → X} (cx : Continuous x) :
    Continuous (fun t => size193 σ B 0 e c (x t)) := by
  unfold size193
  simp only [←as_euclidean_norm]
  exact (asEuclidean.continuous.comp ((readMap215 B 0 σ c e).continuous.comp cx)).norm.div_const _

end
end SlabHeat3D.EulerSum
