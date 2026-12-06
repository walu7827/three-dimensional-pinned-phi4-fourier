import SlabHeat3D.Multi194Lower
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
variable {α : Type*} [DecidableEq α]
variable {h R : ℝ}

variable {β : Type*} [Fintype β] {i : α} {c : β → ℝ}
    {f : Finset α → ℝ} {g : β → Finset α → ℝ}

theorem split_product194 (h : SplitsLabel i c f g) {b : Finset α} (hi : i ∈ b)
    (q : Finpartition b) :
    (∏ t ∈ q.parts,f t)=∑ j,c j*∏ t ∈ q.parts,g j t := by
  obtain ⟨t,ht,it⟩ := q.exists_mem hi
  rw [←prod_erase_mul _ _ ht,h.1 t it,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : (∏ u ∈ q.parts.erase t,f u)=∏ u ∈ q.parts.erase t,g j u := by
    refine prod_congr rfl fun u hu => h.2 u (fun a => ?_) j
    exact (mem_erase.mp hu).1 (q.eq_of_mem_parts (mem_erase.mp hu).2 ht a it)
  rw [e,←prod_erase_mul _ (g j) ht]
  ring

theorem split_cumulant194 (h : SplitsLabel i c f g) :
    SplitsLabel i c (partitionCumulant f) (fun j => partitionCumulant (g j)) := by
  constructor
  · intro b hi
    simp only [partitionCumulant,split_product194 h hi,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  intro b hi j
  refine sum_congr rfl fun q _ => congrArg (_ * ·) (prod_congr rfl fun u hu => ?_)
  exact h.2 u (fun a => hi (q.subset hu a)) j

include p a in
theorem expand_side194 {k : ℕ} [Fintype α] (q : Finpartition (univ : Finset α))
    (e : Fin k ↪ α) (B : Matrix I I ℝ) (x : Fin k → J)
    (F : (Fin k → Option J) → α → Phase n M → ℝ)
    (tg : ∀ t i,Function.HasTemperateGrowth (F t i))
    (atLabel : ∀ t i w,F t (e i) w=(t i).elim (energyChart B w (x i)) (energyChart 1 w))
    (away : ∀ i t u,(∀ j,j≠i → t j=u j) → ∀ r,r≠e i → F t r=F u r) :
    let μ := gibbs n M ν 1 ε
    (∏ b ∈ q.parts,jointCumulant μ (F (fun _ => none)) b)=
      ∑ y,tensorEntry (chartEntry B) x y*
        ∏ b ∈ q.parts,jointCumulant μ (F (fun i => some (y i))) b := by
  intro μ
  apply expand_slots (fun i => chartEntry B (x i)) (fun t => ∏ b ∈ q.parts,jointCumulant μ (F t) b)
  intro i t u ht hu eq
  apply split_product194 _ (mem_univ (e i)) q
  apply split_cumulant194
  apply split_label_moment
  · intro w
    simp only [atLabel,ht,hu,Option.elim_none,Option.elim_some]
    exact energy_chart_sum B w _
  · exact fun r hr j => away i t (u j) (fun l hl => eq l hl j) r hr
  · exact fun j b => (physical_temperate_integrable p zero_le_one a
      (label_product_growth (tg (u j)) b)).1

end
end SlabHeat3D.EulerSum
