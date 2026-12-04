import SlabHeat3D.StaticRankBounds
import SlabHeat3D.SlotComponentSum

namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open scoped NNReal
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
variable (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ W 1) {D : ℝ} (hd : 0≤D)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "ρ" => staticLaw ν g ε v
local notation "J" => SlabCoord I
local notation "E" => max D (1+6*(1/ν^2))
variable (s : Finset α) (x : α) (e : β ↪ α)
    (labels : s.erase x=Finset.univ.map e) (hx : x ∈ s)

variable (p : Site n M) (loc : (β → SlabCoord (Site n M)) → α → Site n M)
    (fixed : ∀ z,loc z x=p) (free : ∀ z j,loc z (e j)=componentSite (z j))
    (F : (β → SlabCoord (Site n M)) → α → Phase n M → ℝ)
    (hf : ∀ z i,SiteTest (loc z i) D (F z i))
local notation "cost" => fun B (r : ℕ) => (2*summedRankBase ν g B*(r:ℝ)^13)^r

include labels hx in
omit [DecidableEq β] in
theorem free_rank_le : Fintype.card β≤s.card := by
  have a : Fintype.card β=s.card-1 := by
    simpa [Finset.card_erase_of_mem hx] using (congrArg Finset.card labels).symm
  omega

include hh hd labels hx fixed free hf

/-- R21 §2 step 2, with absolute values inside both insertion sums.
One fixed site suffices. Each remaining slot ranges over the entire
disjoint union of position and momentum coordinates. -/
theorem slot_cumulant_sums {y : α} (hy : y ∈ s) (hne : x≠y) :
    (∑ z,|jointCumulant (ρ h) (F z) s|)≤cost D s.card ∧
    (∑ z,∑ i,|insertedOnce v (ρ h) (F z) s i|)≤cost E (s.card+1) ∧
    (∑ z,∑ i,∑ j,|insertedTwice v (ρ h) (F z) s i j|)≤cost E (s.card+2) := by
  have hE : 0≤E := hd.trans (le_max_left _ _)
  have r := free_rank_le s x e labels hx
  have u := hartree_gradient_covariance (n:=n) (M:=M) hν hg he hs hh
  let Z := fun (a : β → Bool) (z : β → I) => componentAssignments β (a,z)
  have d (a : β → Bool) (z : β → I) (j : β) : loc (Z a z) (e j)=z j :=
    (free _ j).trans (component_assignment_site a z j)
  have b₀ := summed_rank_base_nonneg hν hg hd
  have b₁ := summed_rank_base_nonneg hν hg hE
  have k : 0<s.card := Finset.card_pos.mpr ⟨x,hx⟩
  refine ⟨?_,?_,?_⟩
  · rw [←one_mul (cost D s.card)]
    apply component_sum_bound _ r b₀ zero_le_one
    intro a
    rw [one_mul]
    exact (pinned_cumulant_sum hν hg he hs hh hd s x e labels hx p
      (fun z => loc (Z a z)) (fun _ => fixed _) (d a) (fun z => F (Z a z))
      (fun _ => hf _) u hy hne).trans (summed_rank_growth hν hg hd k)
  · rw [←one_mul (cost E (s.card+1))]
    apply component_sum_bound _ (show Fintype.card β≤s.card+1 by omega) b₁ zero_le_one
    intro a
    rw [one_mul]
    exact (pinned_first_sum hν hg he hs hh hd s x e labels hx p
      (fun z => loc (Z a z)) (fun _ => fixed _) (d a) (fun z => F (Z a z))
      (fun _ => hf _) u).trans (summed_rank_growth hν hg hE (by omega))
  · rw [←one_mul (cost E (s.card+2))]
    apply component_sum_bound _ (show Fintype.card β≤s.card+2 by omega) b₁ zero_le_one
    intro a
    rw [one_mul]
    exact (pinned_second_sum hν hg he hs hh hd s x e labels hx p
      (fun z => loc (Z a z)) (fun _ => fixed _) (d a) (fun z => F (Z a z))
      (fun _ => hf _) u).trans (summed_rank_growth hν hg hE (by omega))

/-- The differentiated estimates include both interpolation endpoints. -/
theorem slot_cumulant_variations {y : α} (hy : y ∈ s) (hne : x≠y) :
    let f := fun z t => jointCumulant (ρ t) (F z) s
    (∑ z,|f z h|)≤cost D s.card ∧
    (∑ z,|derivWithin (f z) (W 1) h|)≤ε*cost E (s.card+1) ∧
    (∑ z,|iteratedDerivWithin 2 (f z) (W 1) h|)≤ε^2*cost E (s.card+2) := by
  intro f
  obtain ⟨a,d,k⟩ := slot_cumulant_sums hν hg he hs hh hd s x e labels hx p loc fixed free F hf hy hne
  have m (z : β → J) := inserted_derivative_values hν hg he hs hh s x hx
    (β:=β) (fun _ => loc z) (fun _ => F z) (fun _ => hf z) (fun _ => p)
  refine ⟨a,le_trans ?_ (mul_le_mul_of_nonneg_left d he),
    le_trans ?_ (mul_le_mul_of_nonneg_left k (sq_nonneg ε))⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    change |derivWithin (fun t => jointCumulant (ρ t) (F z) s) (W 1) h|≤_
    rw [(m z).1,abs_mul,abs_neg,abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) he
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    change |iteratedDerivWithin 2 (fun t => jointCumulant (ρ t) (F z) s) (W 1) h|≤_
    rw [(m z).2,abs_mul,abs_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) (sq_nonneg ε)

end
end SlabHeat3D
