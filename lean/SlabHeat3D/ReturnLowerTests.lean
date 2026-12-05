import SlabHeat3D.ReturnEvenWick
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

private theorem one_lower (l : ℕ) : (fun _ : Ph => (1:ℂ)) ∈ phasePolys n M l :=
  Submodule.subset_span ⟨0,Nat.zero_le _,_,ParityPolynomial.const 1,by simp⟩

/-- After removing the harmonic quadratic projection all lower tests
vanish. Constants use the separately proved mirror cancellation. -/
theorem return_lower_tests {D : Ph → ℂ} (a : D ∈ phasePolys n M 6)
    (z : Integrable D ρ ∧ (∫ x,D x ∂ρ)=0) (even : ∀ x,D (-x)=D x)
    {K : ComplexSlots J 2} (q : IsHarmonicTwo W D (energyAppellTensor W ρ K)) :
    phasePolys n M 3 ≤ orthogonalTests ρ (D-energyAppellTensor W ρ K) := by
  let Q := energyAppellTensor W ρ K
  let R := D-Q
  have r : R ∈ phasePolys n M 6 := Submodule.sub_mem _ a
    (phase_polys_mono (show 2≤6 by decide) (wick_tensor_mem _ _ K))
  have ev (x) : R (-x)=R x := by
    simp only [R,Q,Pi.sub_apply,even,return_even_wick p he s (k:=1) (by norm_num)]
  have c : (fun _ : Ph => (1:ℂ)) ∈ orthogonalTests ρ R := by
    have u : (fun _ : Ph => (1:ℂ)) ∈ orthogonalTests ρ D := by
      constructor
      · simpa using z.1
      · simpa using z.2
    have v := (harmonic_wick_grade p zero_le_one he s K).2 (one_lower 1)
    exact return_ortho_swap ((orthogonalTests ρ _).sub_mem (return_ortho_swap u) (return_ortho_swap v))
  have t : phasePolys n M 0 ≤ orthogonalTests ρ R := by
    apply wick_span_le p zero_le_one he s
    intro d hd L
    obtain rfl : d=0 := by omega
    have eq : energyAppellTensor W ρ L=(∑ i,L i) • (fun _ : Ph => (1:ℂ)) := by
      funext x
      simp only [energyAppellTensor,harmonic_empty_appell p zero_le_one he s,
        Complex.ofReal_one,one_mul,Pi.smul_apply,smul_eq_mul,mul_one]
    rw [eq]
    exact Submodule.smul_mem _ _ c
  have b := return_even_tests p he s (k:=0) (by norm_num) (phase_polys_growth r) ev t
  apply return_even_tests p he s (k:=2) (by norm_num) (phase_polys_growth r) ev
  apply wick_span_le p zero_le_one he s
  intro d hd L
  by_cases h : d=2
  · subst d
    exact return_ortho_swap (q.2 L)
  exact b (phase_polys_mono (by omega : d≤1) (wick_tensor_mem _ _ L))

end
end SlabHeat3D
