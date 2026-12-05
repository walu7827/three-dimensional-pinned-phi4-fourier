import SlabHeat3D.CollisionParameterSpace
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- Local coordinate changes in R6 preserve the origin. Keep both inverse
identities for the later change of variables and the critical-set inclusion. -/
structure LocalMorsePair {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F G : X → X) : Prop where
  forward_zero : F 0=0
  inverse_zero : G 0=0
  forward_smooth : ContDiffAt ℝ ⊤ F 0
  inverse_smooth : ContDiffAt ℝ ⊤ G 0
  left : ∀ᶠ x in 𝓝 0,G (F x)=x
  right : ∀ᶠ x in 𝓝 0,F (G x)=x

theorem morse_local_inverse {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X] {F : X → X} (z : F 0=0)
    (c : ContDiffAt ℝ ⊤ F 0) (h : Function.Injective (fderiv ℝ F 0)) :
    ∃ G,LocalMorsePair F G := by
  let L := fderiv ℝ F 0
  have s := (LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp h
  let A := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr s)
  have d : HasFDerivAt F A.toContinuousLinearMap 0 := (c.differentiableAt (by simp)).hasFDerivAt
  have nz : (⊤ : WithTop ℕ∞)≠0 := by simp
  let G := c.localInverse d nz
  have e : G (F 0)=0 := c.localInverse_apply_image d nz
  have m : ContDiffAt ℝ ⊤ G (F 0) := c.to_localInverse d nz
  have l : ∀ᶠ x in 𝓝 0,G (F x)=x :=
    (c.hasStrictFDerivAt' d nz).eventually_left_inverse
  have r : ∀ᶠ x in 𝓝 (F 0),F (G x)=x :=
    (c.hasStrictFDerivAt' d nz).eventually_right_inverse
  rw [z] at e m r
  exact ⟨G,z,e,c,m,l,r⟩

end
end SlabHeat3D
