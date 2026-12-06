import SlabHeat3D.TensorCentering
import SlabHeat3D.PartitionConnection
namespace SlabHeat3D
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n M : ℕ} [NeZero M]
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "G" => gibbs n M ν g ε
local notation "H" => referenceGibbs U
local notation "Ph" => Phase n M
local notation "J" => SlabCoord (Site n M)

variable {k l : ℕ} (B : Matrix (Site n M) (Site n M) ℝ)
  (K : ComplexSlots (SlabCoord (Site n M)) k) (L : ComplexSlots (SlabCoord (Site n M)) l)
local notation "A" => leftLabels (Fin k) (Fin l)
local notation "Z" => energyAppellTensor B H K
local notation "W" => energyAppellTensor B H L

/-- R14 (120) before summing site labels. The chart can be the
identity for physical rows or the Hartree chart for projected tensors.
Both times, and any complex coefficients, stay in the two tensors. -/
theorem tensor_partitions (μ : Measure (Phase n M)) (law : μ=G ∨ μ=H) :
    Integrable Z μ ∧ Integrable W μ ∧ Integrable (fun x => conj (Z x)*W x) μ ∧
    centeredPair μ Z W=
      ∑ p ∈ joinedEven A univ,∑ a : Fin k → J,∑ d : Fin l → J,
        (conj (K a)*L d)*∏ b ∈ p.parts,
          (wickBlock μ H (fun i x => energyChart B x (Sum.elim a d i)) A b:ℂ) := by
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  have it {f : Ph → ℝ} (t : Function.HasTemperateGrowth f) : Integrable f μ := by
    rcases law with rfl|rfl
    · exact (physical_temperate_integrable hν hg he t).1
    · exact harmonic_integrable hν hg he hs t
  obtain ⟨i,j,m,e⟩ := centered_pair_sum μ (energyAppell B H) (energyAppell B H) K L
    (fun a => it (energy_appell_growth B H a)) (fun d => it (energy_appell_growth B H d))
    (fun a d => it ((energy_appell_growth B H a).mul (energy_appell_growth B H d)))
  refine ⟨i,j,m,e.trans ?_⟩
  have entry (a : Fin k → J) (d : Fin l → J) :
      wickCovariance μ H (fun i x => energyChart B x (Sum.elim a d i)) A univ=
        ∑ p ∈ joinedEven A univ,∏ b ∈ p.parts,
          wickBlock μ H (fun i x => energyChart B x (Sum.elim a d i)) A b := by
    let F := fun i => energyLeg B (Sum.elim a d i)
    rcases law with rfl|rfl
    · exact gibbs_wick_partitions hν hg he hs F A univ
    · exact harmonic_wick_partitions hν hg he hs F A univ
  simp_rw [tensor_wick_entry,entry,Complex.ofReal_sum,Complex.ofReal_prod,sum_mul]
  rw [sum_comm (s:=joinedEven A univ)]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_comm _ _))

end
end SlabHeat3D
