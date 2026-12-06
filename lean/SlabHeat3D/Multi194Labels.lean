import SlabHeat3D.Multi194Schur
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
variable {h R : ℝ}

variable {k l : ℕ}
local notation "Y" => ComplexSlots J k
local notation "L" => Fin k ⊕ Fin l
local notation "S" => (Finset.univ : Finset L)

open Classical
def others194 (k l : ℕ) :=
  (crossingPartitions (leftLabels (Fin k) (Fin l)) univ).filter twoInputs194

theorem layout194 {q : Finpartition S} (h : twoInputs194 q) :
    ∃ B ∈ q.parts,∃ e : MarkLayout l (l-2),∀ t,Sum.inr (e (.inl t)) ∈ B := by
  obtain ⟨B,hb,i,j,ne,hi,hj⟩ := h
  let pair : LegPair l := ⟨{i,j},mem_powersetCard.mpr ⟨subset_univ _,by simp [ne]⟩⟩
  refine ⟨B,hb,pairLayout pair,fun t => ?_⟩
  have a : pairLayout pair (.inl t) ∈ ({i,j} : Finset _) :=
    (pair.val.orderIsoOfFin (leg_pair_card pair) t).property
  rcases mem_insert.mp a with e|e
  · rw [e]; exact hi
  rw [mem_singleton.mp e]; exact hj

def budget194 (ν : ℝ) (k l : ℕ) := ∑ q ∈ others194 k l,tailBudget194 ν q

include p in
theorem total_pos194 : 0≤budget194 ν k l :=
  sum_nonneg fun _ _ => budget_pos194 p _

theorem size_sum194 {β : Type*} (t : Finset β) (f : β → Y) :
    layerSize (∑ q ∈ t,f q)≤∑ q ∈ t,layerSize (f q) := by
  simp only [layerSize,←sum_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simp only [coeff_length,WithLp.toLp_sum]
  exact norm_sum_le _ _

end
end SlabHeat3D.EulerSum
