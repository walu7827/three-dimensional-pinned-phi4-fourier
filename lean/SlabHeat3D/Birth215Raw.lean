import SlabHeat3D.Birth215Tail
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
local notation "G" => Matrix J J ℝ
local notation "Mat" => Matrix I I ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)
local notation "C₀" => (energyDriftMatrix W)ᵀ
variable {X : Type} [Fintype X]
variable (P Q : RealPoly211)
local notation "F" => board211 P Q C₀
local notation "A" => drift214 W ε P Q
local notation "U" => fun t : ℝ => NormedSpace.exp (t • A)
variable {k : ℕ}
local notation "T" => ComplexSlots J (k+1)
local notation "E" => Real.exp

theorem raw_identity215 (D : G) (B : Mat) {w : ℝ → ℝ} (cw : Continuous w)
    {x : ℝ → T} (cx : Continuous x) :
    let d := fun t i => NormedSpace.exp (t • D) *ᵥ energyPositionRow B i
    let z := mixed215 (tailSignal215 D w x) d d d
    cLength (∫ t,w t • tensor214 (NormedSpace.exp (t • D)) (rawRise B (x t)) ∂μ)=
      cLength (fun y => ∫ t,z y t ∂μ) := by
  intro d z
  have c := cw.smul (tensor_cont215 D (raw_cont215 B cx))
  rw [cLength,cLength,full_three_mass,triple_mass215]
  congr 1
  apply sum_congr rfl; intro v _
  congr 1; funext u
  have h (i : Fin (k+3) → J) :
      Integrable (fun t => (w t • tensor214 (NormedSpace.exp (t • D)) (rawRise B (x t))) i) μ :=
    ((continuous_apply i).comp c).continuousOn.integrableOn_compact isCompact_Icc
  rw [eval_integral (f:=fun t => w t • tensor214 (NormedSpace.exp (t • D)) (rawRise B (x t))) h]
  apply integral_congr_ae; filter_upwards with t
  simp only [Pi.smul_apply,Complex.real_smul,tensor_raw215,Finset.sum_apply,attachThree,attachLeg,
    slot_head_cons,slot_tail_cons,z,d,mixed215,tailSignal215,mul_sum]
  exact sum_congr rfl fun _ _ => by ac_rfl

/-- Apply the three-leg time bound before taking the norm of the integral.
All remaining legs are charged pointwise, with the time weight still squared. -/
theorem raw_bound215 (hr : 0<R) {C B D : ℝ} (hc : 0≤C) (bp : 0≤B) (scale : ε^2*R≤B)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum W W⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {w : ℝ → ℝ} (cw : Continuous w) {x : ℝ → T} (cx : Continuous x)
    (dp : 0≤D) (size : ∀ t ∈ Icc (0:ℝ) R,cLength (x t)≤D) :
    cLength (∫ t,w t • tensor214 (U t) (rawRise W⁻¹ (x t)) ∂μ)≤
      (E (B*‖F‖))^(k+3)*threeCost ν C*Real.sqrt (∫ t,w t^2 ∂μ)*D := by
  dsimp only
  rw [raw_identity215 A W⁻¹ cw cx]
  have q := (birth215 p a s P Q hr hc bp scale decay (tail_mem215 A cw cx)).plain
  refine q.trans ((mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (tail_energy215 p a s P Q scale cw cx size)
      (by positivity : 0≤12*(C*(1/ν^2)^2)))) (by positivity)).trans_eq ?_)
  have wp : 0≤∫ t,w t^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [Real.sqrt_mul (by positivity : 0≤12*(C*(1/ν^2)^2)),Real.sqrt_mul wp,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0≤(E (B*‖F‖))^k),
    Real.sqrt_sq dp,pow_add,threeCost]
  ac_rfl

end
end SlabHeat3D.EulerSum
