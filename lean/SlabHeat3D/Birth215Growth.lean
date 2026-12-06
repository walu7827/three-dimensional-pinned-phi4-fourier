import SlabHeat3D.Birth215Start
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

/-- A single constant is chosen before the level and the damping cutoff.
Keep the sixth-power allowance used in R24 (215). -/
theorem allowance215 (l : ℕ) {X T D : ℝ} (xp : 0≤X) (tp : 0≤T) (dp : 0≤D) :
    ∃ C : ℝ,0≤C ∧ D≤Real.exp C ∧ ∀ i : ℕ,
      stepCost215 l i X T * Real.exp (C*((i:ℝ)+1)^6)≤Real.exp (C*((i+1:ℕ)+1:ℝ)^6) := by
  let C := D+(2*l+6)*(1+X)+T
  have cp : 0≤C := by unfold C; positivity
  have le (x : ℝ) : x≤Real.exp x := by linarith [Real.add_one_le_exp x]
  refine ⟨C,cp,(show D≤C by unfold C; nlinarith [show 0≤(2*(l:ℝ)+6)*(1+X) by positivity]).trans (le _),?_⟩
  intro i
  unfold stepCost215
  rw [←Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right (le _) (Real.exp_pos _).le)
      (le T) tp (by positivity)) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  push_cast
  have d : 2*((l:ℝ)+(i+1))+4≤(2*l+6)*(i+2) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) (Nat.cast_nonneg (α:=ℝ) i)]
  have w : ((i:ℝ)+1)^6+(i+2)≤(i+1+1)^6 := by
    have u : 0≤((i:ℝ)+1+1)^6-((i+1)^6+(i+2)) := by ring_nf; positivity
    exact sub_nonneg.mp u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w cp)
  unfold C
  nlinarith [mul_le_mul_of_nonneg_right d xp,
    mul_nonneg dp (by positivity : 0≤(i:ℝ)+2),mul_nonneg tp (by positivity : 0≤(i:ℝ)+1)]

variable {n M : ℕ} [NeZero M]
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable {R : ℝ}
local notation "C₀" => (energyDriftMatrix W)ᵀ
variable {X : Type} [Fintype X]
variable (P Q : RealPoly211)
local notation "F" => board211 P Q C₀
local notation "A" => drift214 W ε P Q
variable {l : ℕ} (K : ℕ) (H : SlotLevel n M l 0) {g : ℝ → ℂ}
local notation "Z" => state214 W ε P Q K H g
local notation "E" => Real.exp
local notation "N" => (n:ℝ)

/-- First inequality of (215) on a board. The hypotheses on the
constant are exactly the two scalar inequalities of allowance215. -/
theorem tower_bound215 (hn : 0<n) {B b C L D G₀ c : ℝ} (scale : N*ε^2≤b) (hc : 0≤C)
    (op : ‖F‖≤L)
    (decay : ∀ t ∈ Icc (0:ℝ) (N*B),positionMaximum W W⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (cg : Continuous g) (bound : ∀ r ∈ Icc (0:ℝ) B,‖g r‖≤G₀) (size : layerSize H≤D)
    (base : B*((E (b*B*L))^(2*l+4)*(G₀*D))≤E c)
    (step : ∀ i : ℕ,stepCost215 l i (b*B*L) (threeCost ν C*Real.sqrt (b*(B+1)))*
      E (c*((i:ℝ)+1)^6)≤E (c*((i+1:ℕ)+1:ℝ)^6)) :
    ∀ i : ℕ,∀ r ∈ Icc (0:ℝ) B,
      layerSize (Z i r)≤E (c*((i:ℝ)+1)^6)*product215 l K i := by
  intro i
  induction i with
  | zero =>
    intro r hr
    simpa only [Nat.cast_zero,zero_add,one_pow,mul_one,product215] using
      (start_bound215 p a s P Q K H hn scale op cg bound size hr).trans base
  | succ i ih =>
    intro r hr
    have yp := product_pos215 l K i
    have qp := q_pos215 l K (i+1)
    refine (step215 p a s P Q K H hn scale hc op decay cg i
      (mul_nonneg (Real.exp_pos _).le yp.le) ih hr).trans ?_
    rw [product215,mul_assoc (E _),←mul_assoc (stepCost215 ..)]
    exact mul_le_mul_of_nonneg_right (step i) (mul_nonneg yp.le qp.le)

end
end SlabHeat3D.EulerSum
