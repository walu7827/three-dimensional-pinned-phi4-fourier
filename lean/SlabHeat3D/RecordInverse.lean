import SlabHeat3D.RecordLinearSolve
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped ContDiff
variable {T : ℝ≥0}
local notation "H" => Icc (0:ℝ) (T:ℝ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Uniqueness identifies the local inverse without assuming continuity of the solution. -/
theorem smooth_lift_of_unique {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → E} (hf : ContDiff ℝ ∞ F) (hi : Function.Injective F)
    (hd : ∀ x, Function.Bijective (fderiv ℝ F x)) {X : G → E}
    (hc : ContDiff ℝ ∞ (F ∘ X)) : ContDiff ℝ ∞ X := by
  rw [contDiff_iff_contDiffAt]
  intro a
  let L := fderiv ℝ F (X a)
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr (hd _).1) (LinearMap.range_eq_top.mpr (hd _).2)
  have d : HasFDerivAt F (e : E →L[ℝ] E) (X a) :=
    ((hf.differentiable (by simp)) _).hasFDerivAt
  have h := hf.contDiffAt (x:=X a)
  have nz : (∞ : WithTop ℕ∞)≠0 := by simp
  have r : ∀ᶠ y in 𝓝 (F (X a)), F (h.localInverse d nz y)=y :=
    (h.hasStrictFDerivAt' d nz).eventually_right_inverse
  apply ((h.to_localInverse d nz).comp a hc.contDiffAt).congr_of_eventuallyEq
  filter_upwards [hc.continuous.continuousAt (x:=a) |>.eventually r] with b hb
  exact hi hb.symm

variable [FiniteDimensional ℝ E]

theorem record_linear_bijective (A : C(H,E →L[ℝ] E)) :
    Function.Bijective (fun X => X-recordPrimitive (recordAction A X)) := by
  refine ⟨fun _ _ => record_linear_unique A,fun W => ?_⟩
  obtain ⟨X,h,_⟩ := record_linear_solve A W (K:=‖A‖+1) (by positivity)
    (fun t => (A.norm_coe_le_norm t).trans (le_add_of_nonneg_right zero_le_one))
  exact ⟨X,h⟩


end
end SlabHeat3D
