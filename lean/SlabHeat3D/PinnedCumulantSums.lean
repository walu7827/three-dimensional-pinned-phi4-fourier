import SlabHeat3D.InsertedSums
import SlabHeat3D.SummedRankCost
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Conf" => Field n M
variable {α : Type*} [DecidableEq α]
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "ρ" => staticLaw ν g ε v
local notation "J₀" => Set.Icc (0:ℝ) 1
variable {h : ℝ} (hh : h ∈ J₀)
variable {D : ℝ} (hd : 0≤D)

variable {β : Type*} [DecidableEq β] [Fintype β]
variable (s : Finset α) (x : α) (e : β ↪ α)
    (labels : s.erase x=Finset.univ.map e) (hx : x ∈ s)
    (p : Site n M) (loc : (β → Site n M) → α → Site n M)
    (fixed : ∀ z,loc z x=p) (free : ∀ z j,loc z (e j)=z j)
    (F : (β → Site n M) → α → Phase n M → ℝ)
    (hf : ∀ z i,SiteTest (loc z i) D (F z i))
variable (flow : GradientCovarianceBound ν g
  (staticLaw ν g ε (hartreeProfile n M hν hg he hs) h))
local notation "E" => max D (1+6*(1/ν^2))

omit [DecidableEq β] in
private theorem free_count (labels : s.erase x=Finset.univ.map e) (hx : x ∈ s) :
    Fintype.card β=s.card-1 := by
  simpa [Finset.card_erase_of_mem hx] using (congrArg Finset.card labels).symm

include hh hd labels hx fixed free hf flow
/-- Fix one site and sum absolutely over all remaining labelled positions. -/
theorem pinned_cumulant_sum {y : α} (hy : y ∈ s) (hne : x≠y) :
    (∑ z,|jointCumulant (ρ h) (F z) s|)≤summedRankCost ν g D s.card := by
  have hv : ∀ i,0≤v i := fun i => ((physical_hartree_self_consistent hν hg he hs).1 i).1.le
  unfold summedRankCost
  rw [←free_count s x e labels hx]
  exact sum_anchored_bound hν hg (Finset.card_pos.mpr ⟨x,hx⟩) s x e labels hx p loc fixed free _
    (rank_prefactor_nonneg hν hg hd _) (fun z =>
      anchored_rank_decay hν hg he v hv hh hd (loc z) (F z) (hf z) s flow hx hy hne)

theorem pinned_first_sum :
    (∑ z,∑ i,|insertedOnce v (ρ h) (F z) s i|)≤summedRankCost ν g E (s.card+1) := by
  have hE : 0≤E := hd.trans (le_max_left _ _)
  have hr : 0<s.card+1 := Nat.succ_pos _
  have t := sum_anchored_bound hν hg hr s x e labels hx p loc fixed free
    (fun z => ∑ i,|insertedOnce v (ρ h) (F z) s i|)
    (mul_nonneg (rank_prefactor_nonneg hν hg hE _) (tail_cost_nonneg hν hg hr))
    (fun z => sum_inserted_once hν hg he hs hh hd (loc z) (F z) (hf z) s hx flow)
  apply t.trans_eq
  unfold summedRankCost
  rw [mul_assoc,←pow_succ',free_count s x e labels hx]
  have hpos := Finset.card_pos.mpr ⟨x,hx⟩
  rw [show s.card-1+1=s.card+1-1 by omega]

theorem pinned_second_sum :
    (∑ z,∑ i,∑ j,|insertedTwice v (ρ h) (F z) s i j|)≤summedRankCost ν g E (s.card+2) := by
  have hE : 0≤E := hd.trans (le_max_left _ _)
  have hr : 0<s.card+2 := by omega
  have t := sum_anchored_bound hν hg hr s x e labels hx p loc fixed free
    (fun z => ∑ i,∑ j,|insertedTwice v (ρ h) (F z) s i j|)
    (mul_nonneg (rank_prefactor_nonneg hν hg hE _) (sq_nonneg (tailCost ν g (s.card+2))))
    (fun z => sum_inserted_twice hν hg he hs hh hd (loc z) (F z) (hf z) s hx flow)
  apply t.trans_eq
  unfold summedRankCost
  rw [mul_assoc,←pow_add,free_count s x e labels hx]
  have hpos := Finset.card_pos.mpr ⟨x,hx⟩
  rw [show 2+(s.card-1)=s.card+2-1 by omega]


end
end SlabHeat3D
