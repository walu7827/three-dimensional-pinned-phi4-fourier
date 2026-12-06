import SlabHeat3D.Multi194Result
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M L : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "γ" => gibbs n M ν 1 ε
local notation "X" => ComplexSlots (SlabCoord (Site n M)) (L+1)
local notation "H" => harmonicAction U

/-- Use the rectangular estimate on each drift leg before summing. -/
theorem harmonic_column194 (K : X) (k : ℕ) :
    layerSize (act194 (energyAppellGram U γ (k:=k)) (H K))≤
      ∑ h,layerSize (act194 (energyAppellGram U γ (k:=k)) (driftLeg U h K)) := by
  refine le_trans (le_of_eq (congrArg layerSize ?_))
    (size_sum194 univ (fun h => act194 (energyAppellGram U γ (k:=k)) (driftLeg U h K)))
  funext x
  simp only [sum_apply,act194,harmonicAction,mul_sum]
  exact sum_comm

end
end SlabHeat3D.EulerSum
