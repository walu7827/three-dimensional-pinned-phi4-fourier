import SlabHeat3D.Pair194Physical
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
variable {α : Type*} [DecidableEq α] {δ : Type*} [Fintype δ]
variable {N : ℕ} {h R : ℝ}

def rate194 (ν : ℝ) (N : ℕ) := rankRate ν 1 (2*(N+2))

include p in
theorem rate_pos194 (N : ℕ) : 0<rate194 ν N :=
  rank_rate_pos p zero_le_one (by omega)

include p in
private theorem rates194 {r : ℕ} (hr : 0<r) (le : r≤N+2) :
    3*rate194 ν N≤rankRate ν 1 r := by
  have t : (r:ℝ)≤(N:ℝ)+2 := by exact_mod_cast le
  have u := slab_decay_pos p (show (0:ℝ)≤1 from zero_le_one)
  unfold rate194 rankRate
  push_cast
  field_simp
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) r) t 2]

include p in
omit [NeZero M] [DecidableEq α] in
/-- Reserve decay for a specified pair of labels. The anchor can
belong to either slot and need not be one of the marked labels. -/
theorem extract194 {r : ℕ} (hr : 0<r) (le : r≤N+2)
    (b : Finset α) (z : α → I) (w : I) {i j : α} (hi : i ∈ b) (hj : j ∈ b)
    (far : R≤slabDistance (z i) (z j)) :
    (∏ l ∈ b,siteTail ν 1 r w (z l))≤Real.exp (-rate194 ν N*R)*
      ∏ l ∈ b,siteTail ν 1 (2*(N+2)) w (z l) := by
  let D := ∑ l ∈ b,slabDistance w (z l)
  have t (l) (hl : l ∈ b) : slabDistance w (z l)≤D :=
    single_le_sum (f:=fun k => slabDistance w (z k)) (fun _ _ => slab_distance_nonneg _ _) hl
  have d : 0≤D := (slab_distance_nonneg _ _).trans (t i hi)
  have e := far.trans (slab_distance_triangle (z i) w (z j))
  rw [show slabDistance (z i) w=slabDistance w (z i) by
    unfold slabDistance; rw [slab_steps_symm]] at e
  have u := e.trans (add_le_add (t i hi) (t j hj))
  simp only [siteTail,←Real.exp_sum,←Real.exp_add,Real.exp_le_exp,←mul_sum]
  change -rankRate ν 1 r*D≤ -rate194 ν N*R + -rate194 ν N*D
  linarith only [mul_le_mul_of_nonneg_right (rates194 p hr le) d,
    mul_le_mul_of_nonneg_left u (rate_pos194 p N).le]

include p in
theorem sum_sites194 (b : Finset α) (z : δ → α → J) (w : I)
    (sep : ∀ i j,(∀ l ∈ b,z i l=z j l) → i=j) :
    (∑ i,∏ l ∈ b,siteTail ν 1 (2*(N+2)) w (componentSite (z i l)))≤
      (2*SlabHeat3D.tailCost ν 1 (2*(N+2)))^b.card := by
  classical
  let f := fun y : J => siteTail ν 1 (2*(N+2)) w (componentSite y)
  have fp (y) : 0≤f y := site_tail_nonneg _ _ _ _ _
  have u : (∑ y,f y)≤2*SlabHeat3D.tailCost ν 1 (2*(N+2)) := by
    rw [Fintype.sum_sum_type,two_mul]
    have e := site_tail_sum p (show (0:ℝ)≤1 from zero_le_one)
      (show 0<2*(N+2) by omega) w
    exact add_le_add e e
  let enc : δ ↪ (↥b → J) :=
    ⟨fun i l => z i l,fun {i j} e => sep i j (fun l hl => congrFun e ⟨l,hl⟩)⟩
  let g := fun y : ↥b → J => ∏ l,f (y l)
  have t := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map enc))
    (f:=g) (fun _ _ _ => prod_nonneg (fun _ _ => fp _))
  have eq (i) : g (enc i)=∏ l ∈ b,f (z i l) :=
    prod_attach b (fun l => f (z i l))
  rw [sum_map] at t
  simp_rw [eq] at t
  refine t.trans ?_
  unfold g
  rw [←Fintype.prod_sum (fun (_ : ↥b) y => f y),prod_const,card_univ,Fintype.card_coe]
  exact pow_le_pow_left₀ (sum_nonneg fun y _ => fp y) u _

end
end SlabHeat3D.EulerSum
