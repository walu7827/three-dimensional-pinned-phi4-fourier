import SlabHeat3D.Harm219Equation
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
variable {n M k l : ℕ} [NeZero M]
local notation "N" => (n:ℝ)
variable {B : ℝ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s

def forceCost219 (ν b G H : ℝ) (l : ℕ) (D : ℕ → ℝ) : ℕ → ℝ
  | 0 => G*H
  | i+1 => Real.sqrt b*((((2*(l+i)+3:ℕ):ℝ)+1)*Real.sqrt ((1/ν^2)^3)*D i)

variable (P Q : RealPoly211) (K : ℕ) (H : SlotLevel n M l 0)
local notation "Z" => state214 (n:=n) (M:=M) (l:=l) W ε P Q K H

/-- R24 (219) pointwise. Use (214) at the requested level and the
full part of (215) on the preceding level and the differentiated drive. -/
theorem board219 (hn : 0<n) {b L G H₀ : ℝ} (scale : N*ε^2≤b)
    (op : ‖board211 P Q (energyDriftMatrix W)ᵀ‖≤L)
    {w : ℝ → ℂ} (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B)
    {r : ℝ} (wg : ‖w r‖≤G) (size : layerSize H≤H₀) {D E : ℕ → ℝ}
    (full : ∀ i,layerSize (Z w i r)≤D i)
    (vel : ∀ i,layerSize (Z (deriv w) i r)≤E i) (i : ℕ) :
    Real.sqrt n*layerSize (harmonicAction W (Z w i r))≤
      E i+damping214 l K i*D i+forceCost219 ν b G H₀ l D i+
        b*(((2*(l+i)+4:ℕ):ℝ)*(L*D i)) := by
  have np := Nat.cast_nonneg (α:=ℝ) n
  have sn : 1≤Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have h := state_deriv218 W ε P Q K H cw sw i r
  cases i with
  | zero =>
    have gp := (norm_nonneg _).trans wg
    have hp := (layer_size_nonneg _).trans size
    refine equation219 W ε P Q hn scale (damping_pos215 ..) op (full 0) (vel 0) ?_
      (h.unique (input214 W ε P Q K H cw.continuous r))
    rw [smul_layer_size,forceCost219]
    exact (mul_le_mul wg size (layer_size_nonneg _) gp).trans
      (le_mul_of_one_le_left (mul_nonneg gp hp) sn)
  | succ j =>
    refine equation219 W ε P Q hn scale (damping_pos215 ..) op (full (j+1)) (vel (j+1)) ?_
      (h.unique (rise214 W ε P Q K H cw.continuous j r))
    have t := Real.sqrt_le_sqrt scale
    rw [Real.sqrt_mul np,Real.sqrt_sq a] at t
    have m : N*ε≤Real.sqrt n*Real.sqrt b := by
      simpa only [←mul_assoc,Real.mul_self_sqrt np] using mul_le_mul_of_nonneg_left t (Real.sqrt_nonneg n)
    rw [real_size219 _ (mul_nonneg np a),forceCost219,←mul_assoc (Real.sqrt n)]
    exact mul_le_mul m ((direct_raise_size p zero_le_one a s _).trans
      (mul_le_mul_of_nonneg_left (full j) (by positivity))) (layer_size_nonneg _) (by positivity)

end
end SlabHeat3D.EulerSum
