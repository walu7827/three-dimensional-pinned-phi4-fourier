import SlabHeat3D.LocalQuartics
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
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
variable {α : Type*} [DecidableEq α] {D : ℝ} (hd : 0≤D)
variable (loc : α → Site n M) (F : α → Phase n M → ℝ) (hf : ∀ i,SiteTest (loc i) D (F i))
variable (s : Finset α) {r : ℕ} (hr : s.card≤r)

/-- Mark an occurrence, even when several labels refer to the same site. -/
def markDerivative (F : α → Ph → ℝ) (j : α) (v : Ph) (i : α) :=
  if i=j then fun x => fderiv ℝ (F j) x v else F i

include hf
theorem marked_growth (j : α) (v : Ph) (i : α) : TG (markDerivative F j v i) := by
  unfold markDerivative
  split
  · exact phase_direction_temperate (hf j).growth v
  · exact (hf i).growth

theorem marked_value (j : α) (v : Ph) (hv : siteSpeed (loc j) v≤1) (i : α) (x : Ph) :
    |markDerivative F j v i x|≤D*siteRadius (loc i) x^4 := by
  by_cases e : i=j
  · subst i
    rw [markDerivative,if_pos rfl]
    exact ((hf j).direction x v).trans (mul_le_of_le_one_right
      ((abs_nonneg _).trans ((hf j).value x)) hv)
  · rw [markDerivative,if_neg e]
    exact (hf i).value x

/-- For a direction supported at one site the Leibniz sum runs over
exactly its occurrences. -/
theorem site_product_direction (l : I) (v : Ph) (hv : ∀ i,i≠l → siteSpeed i v=0)
    (x : Ph) :
    fderiv ℝ (fun y => ∏ i ∈ s,F i y) x v=
      ∑ j ∈ s.filter (fun j => loc j=l),∏ i ∈ s,markDerivative F j v i x := by
  rw [(HasFDerivAt.finset_prod (u:=s) (fun i _ =>
    ((hf i).growth.1.differentiable (by simp) x).hasFDerivAt)).fderiv,
    ContinuousLinearMap.sum_apply]
  rw [←Finset.sum_subset (Finset.filter_subset (fun j => loc j=l) s) (by
    intro j hj hn
    have ne : loc j≠l := fun e => hn (Finset.mem_filter.mpr ⟨hj,e⟩)
    have t := (hf j).direction x v
    rw [hv _ ne,mul_zero,abs_nonpos_iff] at t
    simp [t])]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Finset.prod_erase_mul s _ (Finset.mem_filter.mp hj).1,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    rw [markDerivative,if_neg (Finset.mem_erase.mp hi).1]
  · rw [markDerivative,if_pos rfl]


end
end SlabHeat3D
