import SlabHeat3D.PinnedVariations
import SlabHeat3D.EnergySlots

namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

local notation "J" => SlabCoord I
variable {β : Type*} [DecidableEq β] [Fintype β]

def componentSite : J → I := Sum.elim id id

def componentAssignments (β : Type*) : ((β → Bool) × (β → I)) ≃ (β → J) where
  toFun z j := if z.1 j then .inr (z.2 j) else .inl (z.2 j)
  invFun a := (fun j => (a j).isRight,fun j => componentSite (a j))
  left_inv z := by
    apply Prod.ext <;> funext j <;> dsimp only <;> cases z.1 j <;> rfl
  right_inv a := by
    funext j
    have e (i : J) : (if i.isRight then Sum.inr (componentSite i) else Sum.inl (componentSite i))=i := by
      cases i <;> rfl
    exact e (a j)

omit [NeZero M] [DecidableEq β] [Fintype β] in
theorem component_assignment_site (a : β → Bool) (z : β → I) (j : β) :
    componentSite (componentAssignments β (a,z) j)=z j := by
  change componentSite (if a j then Sum.inr (z j) else Sum.inl (z j))=z j
  split <;> rfl

theorem raw_component_test (i : J) : SiteTest (componentSite i) 4 (fun x => energyChart 1 x i) := by
  cases i with
  | inl i => simpa [componentSite,energyChart] using site_position_test i
  | inr i => exact site_momentum_test i

/-- Sum all position/momentum choices of the free labels. The insertion
sites have no independent component choices. Absorb the count into the
base at the actual rank r, including those insertions. -/
theorem component_sum_bound (f : (β → J) → ℝ) {r : ℕ} (hr : Fintype.card β≤r)
    {A d : ℝ} (ha : 0≤A) (hd : 0≤d)
    (u : ∀ a : β → Bool,(∑ z,f (componentAssignments β (a,z)))≤d*(A*(r:ℝ)^13)^r) :
    (∑ z,f z)≤d*(2*A*(r:ℝ)^13)^r := by
  classical
  rw [←(componentAssignments β).sum_comp f,Fintype.sum_prod_type]
  apply (Finset.sum_le_sum (fun a _ => u a)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul]
  push_cast
  have a := pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) hr
  apply (mul_le_mul_of_nonneg_right a (show 0≤d*(A*(r:ℝ)^13)^r by positivity)).trans_eq
  rw [mul_assoc (2:ℝ) A, mul_pow (2:ℝ)]
  ring

include hν hg in
theorem summed_rank_base_nonneg {D : ℝ} (hd : 0≤D) : 0≤summedRankBase ν g D := by
  have a := slab_green_bound_pos hν hg
  have d := slab_decay_pos hν hg
  unfold summedRankBase rankBase
  positivity

end
end SlabHeat3D
