import SlabHeat3D.MirrorReturn
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {n M : ℕ} [NeZero M]
local notation "Ph" => Phase n M
open Matrix

open scoped ComplexConjugate
variable {k : ℕ}

theorem return_sign_poly {f : Ph → ℂ} (a : f ∈ phasePolys n M k) :
    (fun x => f (-x)) ∈ phasePolys n M k := by
  unfold phasePolys at a
  induction a using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d,hd,u,t,rfl⟩ := h
    have eq : (fun x => (u (-x):ℂ))=(((-1:ℝ)^d):ℂ) • (fun x => (u x:ℂ)) := by
      funext x
      simp only [t.parity,Complex.ofReal_mul,Pi.smul_apply,smul_eq_mul,Complex.ofReal_pow]
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d,hd,u,t,rfl⟩)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ b c => exact Submodule.add_mem _ b c
  | smul z _ _ b => exact Submodule.smul_mem _ z b

/-- At odd top degree the symmetrized polynomial has lower degree.
Used at degrees five and three in the decomposition of (110). -/
theorem return_even_lower (odd : (-1:ℝ)^(k+1)= -1) {f : Ph → ℂ}
    (a : f ∈ phasePolys n M (k+1)) :
    f+(fun x => f (-x)) ∈ phasePolys n M k := by
  unfold phasePolys at a
  induction a using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d,hd,u,t,rfl⟩ := h
    by_cases e : d=k+1
    · subst d
      have z : (fun x => (u x:ℂ))+(fun x => (u (-x):ℂ))=0 := by
        funext x
        rw [Pi.add_apply,t.parity,odd]
        simp
      rw [z]
      exact Submodule.zero_mem _
    have b : (fun x => (u x:ℂ)) ∈ phasePolys n M k :=
      Submodule.subset_span ⟨d,by omega,u,t,rfl⟩
    exact Submodule.add_mem _ b (return_sign_poly b)
  | zero => rw [zero_add]; exact Submodule.zero_mem _
  | add f g _ _ b c =>
    change f+g+((fun x => f (-x))+(fun x => g (-x))) ∈ _
    rw [add_add_add_comm]
    exact Submodule.add_mem _ b c
  | smul z f _ b =>
    change z • f+z • (fun x => f (-x)) ∈ _
    rw [←smul_add]
    exact Submodule.smul_mem _ _ b

end
end SlabHeat3D
