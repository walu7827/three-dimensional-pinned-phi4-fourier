import SlabHeat3D.Multi194Tail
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
variable {α : Type*} [DecidableEq α]
variable {h R : ℝ}

local notation "E" => max 4 (1+6*(1/ν^2))

def insertion194 (ν : ℝ) (d m : ℕ) :=
  rankPrefactor ν 1 (if m=0 then 4 else max 4 (1+6*(1/ν^2))) (d+m)*SlabHeat3D.tailCost ν 1 (d+m)^m

include p in
theorem insertion_nonneg194 {d : ℕ} (hd : 0<d) (m : ℕ) : 0 ≤ insertion194 ν d m := by
  have e : 0≤E := le_trans (by norm_num : (0:ℝ)≤4) (le_max_left _ _)
  unfold insertion194
  exact mul_nonneg (rank_prefactor_nonneg p zero_le_one (show 0≤(if m=0 then 4 else E) by split <;> first | exact e | norm_num) _)
    (pow_nonneg (tail_cost_nonneg p zero_le_one (by omega)) _)

/-- R7 (58) before summing any original labels. Both inserted site
sums are absolute and the bound retains the original occurrences. -/
theorem inserted194 (hh : h ∈ W) (b : Finset α) {x y : α}
    (hx : x ∈ b) (hy : y ∈ b) (ne : x≠y) (z : α → J) {m : ℕ} (hm : m≤2) :
    |iteratedDerivWithin m (rawCumulant ν 1 ε v₀ b z) W h|≤
      ε^m*(insertion194 ν b.card m*
        ∏ i ∈ b,siteTail ν 1 (b.card+m) (componentSite (z x)) (componentSite (z i))) := by
  let loc := fun i => componentSite (z i)
  let F := fun i w => energyChart 1 w (z i)
  have hf (i) : SiteTest (loc i) 4 (F i) := raw_component_test _
  have flow := hartree_gradient_covariance (n:=n) (M:=M) p zero_le_one a s hh
  have hd : (0:ℝ)≤4 := by norm_num
  have d := inserted_derivative_values p zero_le_one a s hh b x hx
    (β:=Unit) (fun _ => loc) (fun _ => F) (fun _ => hf) (fun _ => loc x)
  unfold rawCumulant
  interval_cases m
  · have hv : ∀ i,0≤v₀ i := fun i =>
      ((physical_hartree_self_consistent p zero_le_one a s).1 i).1.le
    simp only [iteratedDerivWithin_zero,insertion194,if_true,Nat.add_zero,pow_zero,mul_one,one_mul]
    exact anchored_rank_decay p zero_le_one a v₀ hv hh hd loc F hf b flow hx hy ne
  · simp only [iteratedDerivWithin_one,insertion194,if_false,one_ne_zero,pow_one]
    rw [d.1,abs_mul,abs_neg,abs_of_nonneg a]
    exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_inserted_once p zero_le_one a s hh hd loc F hf b hx flow)) a
  · rw [d.2,abs_mul,abs_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_left (((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)).trans
        (sum_inserted_twice p zero_le_one a s hh hd loc F hf b hx flow)) (sq_nonneg ε)

end
end SlabHeat3D.EulerSum
