import SlabHeat3D.Decay226Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

/-- Recover a common size threshold from convergence for every
board-dependent choice. A violating input is selected whenever one exists. -/
theorem select226 {E : ℕ → Type*} [∀ n,Nonempty (E n)]
    (P Q : ∀ n,E n → Prop) (existsInput : ∀ᶠ n in atTop,∃ x,P n x)
    (seq : ∀ y : ∀ n,E n,(∀ᶠ n in atTop,P n (y n)) → ∀ᶠ n in atTop,Q n (y n)) :
    ∀ᶠ n in atTop,∀ x,P n x → Q n x := by
  classical
  have chooseInput (n) : ∃ x,(∃ y,P n y) → P n x ∧ (Q n x → ∀ y,P n y → Q n y) := by
    by_cases h : ∃ y,P n y ∧ ¬Q n y
    · obtain ⟨y,hp,hq⟩ := h
      exact ⟨y,fun _ => ⟨hp,fun q => (hq q).elim⟩⟩
    push Not at h
    by_cases e : ∃ y,P n y
    · obtain ⟨y,hp⟩ := e
      exact ⟨y,fun _ => ⟨hp,fun _ => h⟩⟩
    exact ⟨Classical.arbitrary _,fun q => (e q).elim⟩
  choose y hy using chooseInput
  have h := seq y (existsInput.mono fun n e => (hy n e).1)
  exact (existsInput.and h).mono fun n b => (hy n b.1).2 b.2

end
end SlabHeat3D.EulerSum
