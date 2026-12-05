import SlabHeat3D.ReturnReferenceSign
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "ρ" => referenceGibbs W
open Matrix

open scoped ComplexConjugate

/-- Extract the actual fourth tensor from the normal equations.
The lower part is allowed to contain all degrees up to three. -/
theorem return_fourth_space {f : Ph → ℂ} (a : f ∈ phasePolys n M 4)
    (h : phasePolys n M 3 ≤ orthogonalTests ρ f) :
    ∃ K : ComplexSlots J 4,f=energyAppellTensor W ρ K := by
  let E := energyAppellTensor W ρ (k:=4)
  let V : Submodule ℂ (Ph → ℂ) :=
    { carrier := {g | ∃ K : ComplexSlots J 4,g-E K ∈ phasePolys n M 3}
      zero_mem' := by
        refine ⟨0,?_⟩
        rw [show E 0=0 by ext; simp [E,energyAppellTensor],sub_zero]
        exact Submodule.zero_mem _
      add_mem' := by
        rintro u v ⟨K,b⟩ ⟨L,c⟩
        refine ⟨K+L,?_⟩
        have eq : E (K+L)=E K+E L := by
          funext x
          simp [E,energyAppellTensor,mul_add,sum_add_distrib]
        rw [eq,add_sub_add_comm]
        exact Submodule.add_mem _ b c
      smul_mem' := by
        rintro z u ⟨K,b⟩
        refine ⟨z • K,?_⟩
        have eq : E (z • K)=z • E K := by
          funext x
          simp only [E,energyAppellTensor,Pi.smul_apply,smul_eq_mul,mul_sum]
          exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
        rw [eq,←smul_sub]
        exact Submodule.smul_mem _ z b }
  have sub : phasePolys n M 4 ≤ V := by
    apply wick_span_le p zero_le_one he s
    intro d hd L
    by_cases e : d=4
    · subst d
      exact ⟨L,by change E L-E L ∈ _; rw [sub_self]; exact Submodule.zero_mem _⟩
    refine ⟨0,?_⟩
    rw [show E 0=0 by ext; simp [E,energyAppellTensor],sub_zero]
    exact phase_polys_mono (by omega : d≤3) (wick_tensor_mem _ _ _)
  obtain ⟨K,b⟩ := sub a
  have z := (orthogonalTests ρ (f-E K)).sub_mem
    (return_ortho_swap (h b)) (return_ortho_swap ((harmonic_wick_grade p zero_le_one he s K).2 b))
  exact ⟨K,sub_eq_zero.mp (return_reference_zero p he s (phase_polys_continuous b) z)⟩

end
end SlabHeat3D
