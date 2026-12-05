import SlabHeat3D.AverageWindowSize
import SlabHeat3D.GradeSourceBounds
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
variable {n M k : ℕ} [NeZero M]
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

variable (hn : 0<n) {T : ℝ} (ξ : ℝ)

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

variable (R : ℕ → ℝ) (w : ℝ → ℂ) (K : ComplexSlots (SlabCoord (Site n M)) 2)
local notation "W" => paperWeights R w ξ
local notation "X" => nextLayerX U R W K

local notation "D₀" => timeSize (R 0) w
variable {c C D : ℝ}

/-- The durations and first weight in R21 §3. D is the total
available time, normally (B+1)n. -/
structure SourceSchedule (R : ℕ → ℝ) (w : ℝ → ℂ) (D : ℝ) (k : ℕ) : Prop where
  positive : 0<k
  first : 0<R 0
  mem : MemLp w 2 (volume.restrict (Icc (0:ℝ) (R 0)))
  dur : ∀ i ∈ Set.Ico 1 k,1≤R i
  mono : AntitoneOn R (Set.Ico 1 k)
  total : (∑ i ∈ range k,R i)≤D

theorem SourceSchedule.shorten {R : ℕ → ℝ} {w : ℝ → ℂ} {j k : ℕ}
    (a : SourceSchedule R w D k) (hj : 0<j) (le : j≤k) :
    SourceSchedule R w D j := by
  have sub : Set.Ico 1 j ⊆ Set.Ico 1 k := fun _ h => ⟨h.1,h.2.trans_le le⟩
  refine ⟨hj,a.first,a.mem,fun i hi => a.dur i (sub hi),a.mono.mono sub,?_⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono le) ?_) a.total
  intro i hi _
  by_cases z : i=0
  · exact z.symm ▸ a.first.le
  exact zero_le_one.trans (a.dur i ⟨by omega,mem_range.mp hi⟩)

theorem SourceSchedule.windows {R : ℕ → ℝ} {w : ℝ → ℂ}
    (a : SourceSchedule R w D k) (ξ : ℝ) : layerWindows R (paperWeights R w ξ) 1 k := by
  intro i hi
  by_cases z : i=0
  · subst i
    exact ⟨a.first,paper_weight_mem ξ a.mem _,fun h => False.elim (by omega)⟩
  have e := a.dur i ⟨by omega,hi⟩
  have p := zero_lt_one.trans_le e
  exact ⟨p,paper_weight_mem ξ a.mem _,fun h => ⟨e,paper_weight_unit w ξ h p⟩⟩

theorem incoming_size (control : LayerControl U D c) (a : SourceSchedule R w D k) :
    layerSize (X k)≤layerFactor c k*(laterProduct R k*(D₀*layerSize K)) := by
  have b := (control R W K k 1 a.positive zero_lt_one (a.windows ξ) a.total).1
  rw [(first_weight_sizes R w ξ).1] at b
  exact (le_add_of_nonneg_left (layer_size_nonneg _)).trans b

/-- Use the degree of the last incoming observable only to check
smallness. Local estimates still use the degree of their own layer. -/
structure SourceDegreeBudget (ν g ε C : ℝ) (k : ℕ) : Prop where
  full : fullGradeExponent ν g≤C
  gram : 2*gradeExponent ν g≤C
  small : ε*Real.exp (C*(((2*k+4:ℕ):ℝ)+1)^4)≤1/10

theorem SourceDegreeBudget.at_degree (a : SourceDegreeBudget ν g ε C k)
    (he : 0≤ε) {b : ℕ} (le : b≤2*k+4) :
    ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10 := by
  have cp : 0≤C := by
    have h := a.gram
    unfold gradeExponent at h
    linarith [le_max_left (0:ℝ) (degreeExponent ν g)]
  apply le_trans _ a.small
  gcongr

theorem incoming_degree (j : ℕ) : layerPred (j+1)+1=2*j+4 := by
  rw [layer_degree]; omega

end
end SlabHeat3D
