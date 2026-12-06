import SlabHeat3D.Multi194Block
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
variable {h R : ℝ}

variable {S : Finset α} (q : Finpartition S)
local notation "F" => fun (z : α → J) b => rawCumulant ν 1 ε v₀ b z

def weight194 (ν : ℝ) {S : Finset α} (q : Finpartition S) :=
  ∏ b ∈ q.parts,blockCost194 ν S.card b.card

include p in
theorem weight_pos194 : 0≤weight194 ν q :=
  prod_nonneg fun _ hb => block_pos194 p (card_pos.mpr (q.nonempty_of_mem_parts hb))

variable (z : δ → α → SlabCoord (Site n M))
    (anchor : ∀ b ∈ q.parts,∃ x ∈ b,∃ y ∈ b,x≠y ∧ ∃ w,∀ l,z l x=w)
    (sep : ∀ l t,(∀ i ∈ S,z l i=z t i) → l=t)
    {B : Finset α} (hb : B ∈ q.parts) {i j : α} (hi : i ∈ B) (hj : j ∈ B)
    (far : ∀ l,R≤slabDistance (componentSite (z l i)) (componentSite (z l j)))
include anchor sep hb hi hj far

/-- Keep one distance factor in the marked block, even when the
interpolation derivatives hit other blocks. -/
theorem partition_tail194 (hh : h ∈ W) (k : Finset α → ℕ) (m : ℕ) (hm : m≤2)
    (total : (∑ b ∈ q.parts,k b)=m) :
    (∑ l,|variedProduct q.parts (F (z l)) k h|)≤
      ε^m*(Real.exp (-rate194 ν S.card*R)*weight194 ν q) := by
  let t := fun b => if b=B then R else 0
  let cost := fun b : Finset α =>
    ε^(k b)*Real.exp (-rate194 ν S.card*t b)*blockCost194 ν S.card b.card
  have eq : (∏ b ∈ q.parts,cost b)=
      ε^m*(Real.exp (-rate194 ν S.card*R)*weight194 ν q) := by
    unfold cost weight194
    rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,total,←Real.exp_sum,
      ←mul_sum,mul_assoc]
    simp [t,hb]
  rw [←eq]
  apply partition_row_product q z sep
    (fun b l => iteratedDerivWithin (k b) (F (z l) b) W h) cost
  · intro b _ l r e
    have u : rawCumulant ν 1 ε v₀ b (z l)=rawCumulant ν 1 ε v₀ b (z r) := by
      funext w
      exact joint_cumulant_congr _ _ (fun i hi => by rw [e i hi])
    dsimp only
    rw [u]
  intro b hq u inj
  obtain ⟨x,hx,y,hy,ne,w,fix⟩ := anchor b hq
  have km := single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) hq
  have le := card_le_card (q.subset hq)
  have l : k b≤2 := by omega
  by_cases e : b=B
  · subst b
    simp only [cost,t,if_true]
    exact block_tail194 p a s hh B le hx hy ne hi hj (fun d => z (u d)) w
      (fun _ => fix _) inj (fun _ => far _) l
  unfold cost
  exact block_tail194 p a s hh b le hx hy ne hx hx (fun d => z (u d)) w
    (fun _ => fix _) inj (fun _ => by simp [t,e,slab_distance_self]) l

end
end SlabHeat3D.EulerSum
