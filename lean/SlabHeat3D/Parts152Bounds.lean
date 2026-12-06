import SlabHeat3D.Parts152Pair
import SlabHeat3D.Parts152Integral
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Δ" => gap149 U ν ε
open Matrix

def cost152 (ν d : ℝ) :=
  |symCost149 ν*(longRows44 ν d^4+2*longRows44 ν d^3)| *longRows44 ν d^2

def remCost152 (ν d : ℝ) := 6*gapCost149 ν^2*longRows44 ν d^2*longRows44 ν d^2

theorem cost152_nonneg (ν d : ℝ) : 0≤cost152 ν d := by unfold cost152; positivity

theorem pair152_sub {X Y : Mat} {b c : ℝ} (x : PairBound X b) (y : PairBound Y c) :
    PairBound (X-Y) (b+c) := by
  have h := return_pair_add x (input_pair_scale y (-1))
  simpa only [norm_neg,norm_one,one_mul,neg_one_mul,sub_eq_add_neg] using h

theorem q152_bounds (hp : 0<ε) {A : Mat} {d L T : ℝ} (k : 0≤d) (h : PairBound A d)
    (l : 0≤L) (u : L≤T) (v w y z : Fin 4) (ξ : ℝ) :
    PairBound (q152 U K Δ ε A v w y z L T ξ) ((T-L)*(cost152 ν d*ε)) ∧
    PairBound (ends152 U K Δ ε A v w y z L T ξ) (2*(cost152 ν d*ε)) := by
  let m := symCost149 ν*(longRows44 ν d^4+2*longRows44 ν d^3)
  have b (t) (ht : 0≤t) (i) : ‖coeff152 U K Δ ε A v w t i‖≤|m| *ε :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans
      (r17_150_bounds p a s hp k h ht v w i).1).trans (mul_le_mul_of_nonneg_right (le_abs_self m) a)
  have j : 0≤|m| *ε := by positivity
  have eq : cost152 ν d*ε=|m| *ε*longRows44 ν d^2 := by unfold cost152 m; ring
  rw [eq,two_mul]
  exact ⟨lift152_pair p a s k h l u y z _ (coeff152_cont p a s A v w) j b ξ,
    pair152_sub (point152_pair p a s k h l y z _ j (b L l) ξ)
      (point152_pair p a s k h (l.trans u) y z _ j (b T (l.trans u)) ξ)⟩

theorem ordered152_bound (hp : 0<ε) {A : Mat} {d L T : ℝ} (k : 0≤d) (h : PairBound A d)
    (l : 0≤L) (u : L≤T) (v w y z : Fin 4) (ξ : ℝ) :
    PairBound (lift151 U A y z (ordered152 U Δ A v w) L T ξ)
      ((T-L)*(remCost152 ν d*ε^4)) := by
  let m := 3*gapCost149 ν^2*longRows44 ν d^2*ε^4
  have b (t) (ht : 0≤t) (i) : ‖ordered152 U Δ A v w t i‖≤m+m :=
    (norm_add_le _ _).trans (add_le_add (r17_150_bounds p a s hp k h ht v w i).2
      (r17_150_bounds p a s hp k h ht w v i).2)
  rw [show remCost152 ν d*ε^4=(m+m)*longRows44 ν d^2 by unfold remCost152 m; ring]
  exact lift152_pair p a s k h l u y z _ (ordered152_cont U Δ A v w)
    (by unfold m; positivity) b ξ

end
end SlabHeat3D.EulerSum
