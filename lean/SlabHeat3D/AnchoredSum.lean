import SlabHeat3D.SlabRankDecay
import SlabHeat3D.SlabExponentialSum

namespace SlabHeat3D
open Finset Matrix Filter
open scoped Matrix Real Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Conf" => Field n M

def siteTail (ν g : ℝ) (r : ℕ) (i j : I) :=
  Real.exp (-rankRate ν g r*slabDistance i j)

def tailCost (ν g : ℝ) (r : ℕ) :=
  (2*(1+1/rankRate ν g r))^3

variable {ν g : ℝ} (hν : 0<ν) (hg : 0≤g) {r : ℕ} (hr : 0<r)

omit [NeZero M] in
theorem site_tail_nonneg (ν g : ℝ) (r : ℕ) (i j : I) : 0≤siteTail ν g r i j :=
  (Real.exp_pos _).le

include hν hg hr
theorem tail_cost_nonneg : 0≤tailCost ν g r := by
  have t := rank_rate_pos hν hg hr
  unfold tailCost
  positivity

theorem site_tail_sum (i : I) : (∑ j,siteTail ν g r i j)≤tailCost ν g r :=
  slab_exponential_sum i (rank_rate_pos hν hg hr)

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]

/-- One fixed label and all assignments of the remaining labels.
The sites need not be distinct, and the test coefficients may vary
with the assignment. -/
theorem sum_anchored_bound (s : Finset α) (x : α) (e : β ↪ α)
    (hs : s.erase x=Finset.univ.map e) (hx : x ∈ s)
    (p : I) (loc : (β → I) → α → I)
    (fixed : ∀ z,loc z x=p) (free : ∀ z j,loc z (e j)=z j)
    (f : (β → I) → ℝ) {A : ℝ} (ha : 0≤A)
    (bound : ∀ z,f z≤A*∏ j ∈ s,siteTail ν g r (loc z x) (loc z j)) :
    (∑ z,f z)≤A*tailCost ν g r^(Fintype.card β) := by
  have t (z) : f z≤A*∏ j,siteTail ν g r p (z j) := by
    have h := bound z
    rw [←Finset.mul_prod_erase s _ hx,hs,Finset.prod_map] at h
    simp only [fixed,free,siteTail,slab_distance_self,mul_zero,Real.exp_zero,one_mul] at h
    exact h
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun z _ => t z)).trans
  rw [←Finset.mul_sum,←Fintype.prod_sum (fun (_ : β) j => siteTail ν g r p j),
    Finset.prod_const,Finset.card_univ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Finset.sum_nonneg fun j _ => site_tail_nonneg _ _ _ _ _) (site_tail_sum hν hg hr p) _) ha


end
end SlabHeat3D
