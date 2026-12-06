import SlabHeat3D.LayerSourceTerms
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

variable (hn : 0<n) {T : ℝ} (ξ : ℝ)

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

variable (R : ℕ → ℝ) (w : ℝ → ℂ) (K : ComplexSlots (SlabCoord (Site n M)) 2)
local notation "W" => paperWeights R w ξ
local notation "X" => nextLayerX U R W K

local notation "I₀" => incomingRead hν hg he ξ hs R w K T
local notation "M₀" => averageRead hν hg he ξ hs R w K T
local notation "Z₀" => terminalRead hν hg he ξ hs R w K T
local notation "E₀" => remainderRead hν hg he ξ hs R w K T
local notation "A₀" => markIntegral (R 0) w
local notation "D₀" => timeSize (R 0) w
local notation "H₀" => Real.sqrt (T/((n:ℝ)+1))
variable {c C D : ℝ}

include hn in
/-- R20 (178) on the iterates of R21 (183). The layer in the paper
is j+1. Only the initial endpoint has been cancelled. -/
theorem layer_source_identity (ht : 0≤T) (control : LayerControl U D c)
    {j : ℕ} (hj : 0<j) (first : 0<R 0)
    (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) (R 0))))
    (dur : ∀ i ∈ Set.Ico 1 (j+1),1≤R i) (mono : AntitoneOn R (Set.Ico 1 (j+1)))
    (win : (∑ i ∈ range (j+1),R i)≤D)
    (hc : fullGradeExponent ν g≤C)
    (small : ε*Real.exp (C*((2:ℝ)*(j+1:ℕ)+3)^4)≤1/10) :
    I₀ j=M₀ j-Z₀ j+(ε:ℂ)*I₀ (j+1)+E₀ j ∧
    ‖E₀ j‖≤H₀*(Real.exp (C*((2:ℝ)*(j+1:ℕ)+3)^4)*
      (layerFactor c (j+1)*laterProduct R (j+1)*layerSize K)*ε*
      (A₀+D₀/Real.sqrt (R j)+ε*D₀)) := by
  obtain ⟨pr,windows⟩ := paper_layer_windows ξ R w hj first hw dur mono
  obtain ⟨y,A,e,q,ey,h,u,⟨hu,_,bound⟩,_⟩ := layer_grade_error hν hg he hs hn control K
    (Nat.succ_pos j) pr windows win hc small
  have hk : 2≤layerPred (j+1) := by rw [layerPred]; omega
  let x : symmetricTensors J (layerPred (j+1)+1) :=
    ⟨X j,next_layer_symmetric U R W K j⟩
  have a := signed_source_step hν hg he hn ξ hs ht hk pr x y
    (ey.trans (later_triangle hν hg he ξ hs R w K hj)) A h.grade (grade_growth hu) bound
  dsimp only at a
  rw [ey,←physical_grade_eq hν hg he hu,if_neg (by omega : j+1≠1),
    (first_weight_sizes R w ξ).1,(first_weight_sizes R w ξ).2] at a
  exact a

end
end SlabHeat3D
