import SlabHeat3D.Marks215Start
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

/-- R24 (215), second inequality on the board. As in the first inequality,
the two scalar bounds on c come from allowance215, now using the larger
of the full and marked costs. The initial history still needs both bounds. -/
theorem tower_marks215 (hn : 0<n) {B b C Z L₀ D D₀ G₀ c : ℝ}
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
    ∀ i : ℕ,∀ r ∈ Icc (0:ℝ) B,∀ h : ℝ,0≤h → h≤(B-r)*n →
      reads215 W h (Z₀ i r)
        (E (c*((i:ℝ)+1)^6)*(product215 l K i/q215 l K i)*delay193 h) := by
  have cost (i : ℕ) {T₀ : ℝ}
      (le : T₀≤max (threeCost ν C*Real.sqrt (b*(B+1))) (markCost215 ν C B b Z)) :
      stepCost215 l i (b*B*L₀) T₀*E (c*((i:ℝ)+1)^6)≤E (c*((i+1:ℕ)+1:ℝ)^6) :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left le (by positivity)) (Real.exp_pos _).le) (step i)
  have full := tower_bound215 p a s P Q K H hn scale hc.le op
    (by rwa [mul_comm N B]) cg bound size (max_le_iff.mp base).1 (fun i => cost i (le_max_left ..))
  intro i
  induction i with
  | zero =>
    intro r hr h hp win j e σ u
    simp only [Nat.cast_zero,zero_add,one_pow,mul_one,quotient_zero215]
    exact (start_marks215 p a s P Q K H hn scale zp dp op outer cg bound seed hr hp win e σ u).trans
      (mul_le_mul_of_nonneg_right (max_le_iff.mp base).2 (delay193_pos hp).le)
  | succ i ih =>
    intro r hr h hp win j e σ u
    have ep := (Real.exp_pos (c*((i:ℝ)+1)^6)).le
    have pp := (product_pos215 l K i).le
    have yp := div_nonneg pp (q_pos215 l K i).le
    have pay := mul_le_mul_of_nonneg_left (pay_q215 l K i) ep
    rw [mul_left_comm] at pay
    refine (marks_step215 p a s P Q K H hn scale hc zp op decay outer cg i
      (mul_nonneg ep pp) (mul_nonneg ep yp) pay (full i) ih hr hp win e σ u).trans ?_
    rw [quotient_step215,←mul_assoc (stepCost215 ..)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (cost i (le_max_right ..)) pp) (delay193_pos hp).le

end
end SlabHeat3D.EulerSum
