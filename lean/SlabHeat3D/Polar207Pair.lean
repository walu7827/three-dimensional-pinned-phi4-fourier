import SlabHeat3D.Polar207Transfer
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M] {ν : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {k : ℕ}
local notation "X" => ComplexSlots J (k+1)
variable {ε B : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "R" => fun η => (Real.sqrt n)⁻¹+|η/(n:ℝ)|
local notation "Z" => Z206 (n:=n) (M:=M) ν

theorem bracket_grade207 (hn : 0<n) (hb : 0≤B) (η : ℝ) (x : X) :
    bracket196 p a s B η x=grade200 p a s hn (mul_nonneg hb (Nat.cast_nonneg n)) (η/n) x := by
  rw [bracket196,grade_sym199]
  rfl

/-- The exact remainder in the first equality of (207), with the two
orders of open drift kept inside the same true source evaluation. -/
theorem pair_split207 (hn : 0<n) (hb : 0≤B) (η : ℝ) (h : Fin (k+1)) (x : X) :
    let f := fun y : X => bracket196 p a s B η y
    let E := comm207 (energyDriftMatrix U)ᵀ Z-(infiniteBoard205 ν-D206 ν)
    f (leg194 (infiniteBoard205 ν-D206 ν) h x)=
      f (harmonicAction U (leg194 Z h x))-f (leg194 Z h (harmonicAction U x))-f (leg194 E h x) := by
  dsimp only
  simp_rw [bracket_grade207 p a s hn hb]
  rw [leg_diff207 (comm207 _ _),harmonic_comm207,map_sub,map_sub]
  abel

theorem pair_bound207 (hn : 0<n) (hb : 0≤B) (η : ℝ) (h : Fin (k+1)) (x : X)
    {L b C e : ℝ} (lp : 0≤L) (cp : 0≤C) (c : ‖Z‖≤C)
    (u : dualEstimate201 (M:=M) (n:=n) p a s B η k L) (v : tensorEstimate201 U η x b)
    (w : layerSize (leg194 (comm207 (energyDriftMatrix U)ᵀ Z-
      (infiniteBoard205 ν-D206 ν)) h x)≤e) :
    ‖bracket196 p a s B η (leg194 (infiniteBoard205 ν-D206 ν) h x)‖≤
      2*R η*(L*(C*b))+L*e := by
  have rp : 0≤R η := by positivity
  have t (y : X) {d : ℝ} (q : layerSize y≤d) : layerSize (leg194 Z h y)≤C*d :=
    (leg_size202 _ _ _).trans (mul_le_mul c q (layer_size_nonneg _) cp)
  have eq := pair_split207 p a s hn hb η h x
  dsimp only at eq
  rw [eq]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (u _).1).trans ?_)
  refine (add_le_add (add_le_add ((u _).2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (t _ v.1) lp) rp)) ((u _).1.trans
    (mul_le_mul_of_nonneg_left (t _ v.2) lp))) (mul_le_mul_of_nonneg_left w lp)).trans_eq ?_
  ring

end
end SlabHeat3D.EulerSum
