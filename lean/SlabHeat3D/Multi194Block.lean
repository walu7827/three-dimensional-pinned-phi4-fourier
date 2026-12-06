import SlabHeat3D.Multi194Insert
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "v₀" => hartreeProfile n M p zero_le_one a s
local notation "W" => Set.Icc (0:ℝ) 1
variable {α : Type*} [DecidableEq α] {δ : Type*} [Fintype δ]
variable {N : ℕ} {h R : ℝ}

def blockCost194 (ν : ℝ) (N d : ℕ) :=
  (∑ m ∈ range 3,insertion194 ν d m)*(2*SlabHeat3D.tailCost ν 1 (2*(N+2)))^d

include p in
theorem block_pos194 {d : ℕ} (hd : 0<d) : 0≤blockCost194 ν N d :=
  mul_nonneg (sum_nonneg fun m _ => insertion_nonneg194 p hd m)
    (pow_nonneg (mul_nonneg (by norm_num) (tail_cost_nonneg p zero_le_one (by omega))) _)

/-- A row or column may fix additional labels. The same bound holds
after restricting to any family with the stated separation. -/
theorem block_tail194 (hh : h ∈ W) (b : Finset α) (le : b.card≤N) {x y i j : α}
    (hx : x ∈ b) (hy : y ∈ b) (ne : x≠y) (hi : i ∈ b) (hj : j ∈ b)
    (z : δ → α → J) (w : J) (fixed : ∀ l,z l x=w)
    (sep : ∀ l t,(∀ u ∈ b,z l u=z t u) → l=t)
    (far : ∀ l,R≤slabDistance (componentSite (z l i)) (componentSite (z l j)))
    {m : ℕ} (hm : m≤2) :
    (∑ l,|iteratedDerivWithin m (rawCumulant ν 1 ε v₀ b (z l)) W h|)≤
      ε^m*Real.exp (-rate194 ν N*R)*blockCost194 ν N b.card := by
  have k := card_pos.mpr ⟨x,hx⟩
  let C := ∑ t ∈ range 3,insertion194 ν b.card t
  have c : insertion194 ν b.card m≤C :=
    single_le_sum (f:=insertion194 ν b.card) (fun t _ => insertion_nonneg194 p k t)
      (mem_range.mpr (by omega))
  have cp := (insertion_nonneg194 p k m).trans c
  let A := ε^m*Real.exp (-rate194 ν N*R)
  have ap : 0≤A := mul_nonneg (pow_nonneg a _) (Real.exp_pos _).le
  unfold blockCost194
  rw [←mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_sites194 (N:=N) p b z (componentSite w) sep) (mul_nonneg ap cp))
  rw [mul_sum]
  apply sum_le_sum; intro l _
  have e := extract194 p (show 0<b.card+m by omega) (show b.card+m≤N+2 by omega) b
    (fun u => componentSite (z l u)) (componentSite w) hi hj (far l)
  have t := inserted194 p a s hh b hx hy ne (z l) hm
  rw [fixed] at t
  refine t.trans ((mul_le_mul_of_nonneg_left (mul_le_mul c e
    (prod_nonneg fun _ _ => site_tail_nonneg _ _ _ _ _) cp) (pow_nonneg a _)).trans_eq ?_)
  unfold C
  ring

end
end SlabHeat3D.EulerSum
