import SlabHeat3D.Seed217Mean
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
variable {k d : ℕ}
variable {R : ℝ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable (P Q : RealPoly211)
local notation "F" => board211 P Q (energyDriftMatrix W)ᵀ
local notation "A" => drift214 W ε P Q
local notation "U" => fun t : ℝ => NormedSpace.exp (t • A)
local notation "O" => fun t : ℝ => NormedSpace.exp ((ε^2*t) • F)
variable {l : ℕ} (K : ℕ) (H : SlotLevel n M l 0) {g : ℝ → ℂ}
local notation "Z₀" => state214 W ε P Q K H g
local notation "N" => (n:ℝ)

local notation "E" => Real.exp

/-- Use the same allowance for both lines of (215), keeping the
undiscarded level-zero average for the uniform limit (217). -/
theorem board217 (hn : 0<n) {B b C Z L₀ D D₀ G₀ c : ℝ}
    (scale : N*ε^2≤b) (hc : 0<C) (zp : 0≤Z) (dp : 0≤D) (op : ‖F‖≤L₀)
    (decay : ∀ t ∈ Icc (0:ℝ) (B*n),positionMaximum W W⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (outer : ∀ t ∈ Icc (0:ℝ) (B*n),∀ h,outer215 W (O t) h h Z ∧ outer215 W (U t) h (t+h) Z)
    (cg : Continuous g) (bound : ∀ r ∈ Icc (0:ℝ) B,‖g r‖≤G₀)
    (size : layerSize H≤D₀)
    (seed : ∀ h : ℝ,0≤h → h≤B*n → reads215 W h H (D*delay193 h))
    (base : max (B*(E (b*B*L₀)^(2*l+4)*(G₀*D₀)))
      (B*(E (b*B*L₀)^(2*l+4)*(Z*(G₀*D))))≤E c)
    (step : ∀ i : ℕ,stepCost215 l i (b*B*L₀)
      (max (threeCost ν C*Real.sqrt (b*(B+1))) (markCost215 ν C B b Z))*
      E (c*((i:ℝ)+1)^6)≤E (c*((i+1:ℕ)+1:ℝ)^6)) :
    ∀ r ∈ Icc (0:ℝ) B,∀ h : ℝ,0≤h → h≤(B-r)*n →
      reads215 W h (Z₀ 0 r) (E (b*B*L₀)^(2*l+4)*(Z*(G₀*D))*mean217 B n) ∧
      ∀ i : ℕ,layerSize (Z₀ i r)≤E (c*((i:ℝ)+1)^6)*product215 l K i ∧
        reads215 W h (Z₀ i r)
          (E (c*((i:ℝ)+1)^6)*(product215 l K i/q215 l K i)*delay193 h) := by
  intro r hr h hp win
  constructor
  · intro j e σ u
    have gp := (norm_nonneg _).trans (bound r hr)
    refine (input_marks215 p a s P Q K H hn scale zp dp op outer cg bound seed hr hp win e σ u).trans ?_
    rw [mean217,mul_left_comm (n:ℝ)⁻¹]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mean_le217 hr hp) (by positivity)) (by positivity)
  intro i
  constructor
  · refine tower_bound215 p a s P Q K H hn scale hc.le op (by rwa [mul_comm N B])
      cg bound size (max_le_iff.mp base).1 ?_ i r hr
    intro j
    refine le_trans ?_ (step j)
    unfold stepCost215
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)) (Real.exp_pos _).le
  · intro j e σ u
    exact tower_marks215 p a s P Q K H hn scale hc zp dp op decay outer cg bound size seed base step
      i r hr h hp win e σ u

end
end SlabHeat3D.EulerSum
