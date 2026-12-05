import SlabHeat3D.ReturnLowerTests
import SlabHeat3D.ReturnFourthSpace
import SlabHeat3D.IntegratedSixthProjection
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

/-- Identify the remaining degree-four component by its normal
equations against every fourth Wick tensor. Equality is pointwise. -/
theorem return_grades {D : Ph → ℂ} (a : D ∈ phasePolys n M 6)
    (z : Integrable D ρ ∧ (∫ x,D x ∂ρ)=0) (even : ∀ x,D (-x)=D x)
    {K : ComplexSlots J 2} (q : IsHarmonicTwo W D (energyAppellTensor W ρ K))
    {L : ComplexSlots J 6} (h : IsTopWickProjection W D L) :
    ∃ A : ComplexSlots J 4,
      D-energyAppellTensor W ρ K=energyAppellTensor W ρ A+energyAppellTensor W ρ L ∧
      ∀ V : ComplexSlots J 4,D-energyAppellTensor W ρ A ∈
        orthogonalTests ρ (energyAppellTensor W ρ V) := by
  let Q := energyAppellTensor W ρ K
  let S := energyAppellTensor W ρ L
  let F := D-Q-S
  have kq : Q ∈ phasePolys n M 2 := wick_tensor_mem _ _ _
  have b : F ∈ phasePolys n M 5 := by
    unfold F
    rw [sub_right_comm]
    exact Submodule.sub_mem _ h.1 (phase_polys_mono (by decide : 2≤5) kq)
  have ev : (fun x => F (-x))=F := by
    funext x
    simp only [F,Q,S,Pi.sub_apply,even,return_even_wick p he s (k:=1) (by norm_num),
      return_even_wick p he s (k:=5) (by norm_num)]
  have m : F ∈ phasePolys n M 4 := by
    have u := return_even_lower (k:=4) (by norm_num) b
    rw [ev,←two_smul ℂ] at u
    simpa using (phasePolys n M 4).smul_mem (2:ℂ)⁻¹ u
  have t : phasePolys n M 3 ≤ orthogonalTests ρ F := by
    intro g hg
    have i := return_lower_tests p he s a z even q hg
    have j := (harmonic_wick_grade p zero_le_one he s L).2
      (phase_polys_mono (by decide : 3≤5) hg)
    exact return_ortho_swap ((orthogonalTests ρ g).sub_mem (return_ortho_swap i) (return_ortho_swap j))
  obtain ⟨A,w⟩ := return_fourth_space p he s m t
  refine ⟨A,sub_eq_iff_eq_add.mp w,fun V => ?_⟩
  have eq : D-energyAppellTensor W ρ A=Q+S := by rw [←w]; unfold F; abel
  rw [eq]
  refine Submodule.add_mem _ ((harmonic_wick_grade p zero_le_one he s V).2
    (phase_polys_mono (by decide : 2≤3) kq)) ?_
  exact return_ortho_swap ((harmonic_wick_grade p zero_le_one he s L).2
    (phase_polys_mono (by decide : 4≤5) (wick_tensor_mem _ _ V)))

end
end SlabHeat3D
