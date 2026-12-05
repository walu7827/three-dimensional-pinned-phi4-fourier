import SlabHeat3D.SlidingScale
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Euclidean operator norm for the complex energy arrays in (51)–(52). -/
def energyOp (A : α → α → ℂ) : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α :=
  (Matrix.toEuclideanLin (A : Matrix α α ℂ)).toContinuousLinearMap

theorem energy_op_apply (A : α → α → ℂ) (v : α → ℂ) :
    energyOp A (WithLp.toLp 2 v)=WithLp.toLp 2 (fun a => ∑ b,A a b*v b) :=
  Matrix.toLpLin_apply 2 2 (A : Matrix α α ℂ) _

theorem energy_op_bound (A : α → α → ℂ) {C : ℝ} (cp : 0≤C)
    (h : ∀ v : α → ℂ,cLength (fun a => ∑ b,A a b*v b)≤C*cLength v) :
    ‖energyOp A‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ cp
  intro v
  change ‖energyOp A (WithLp.toLp 2 v.ofLp)‖≤C*‖WithLp.toLp 2 v.ofLp‖
  rw [energy_op_apply,←coeff_length,←coeff_length]
  exact h _

theorem energy_op_action (A : α → α → ℂ) (v : α → ℂ) :
    cLength (fun a => ∑ b,A a b*v b)≤‖energyOp A‖*cLength v := by
  rw [coeff_length,coeff_length,←energy_op_apply]
  exact ContinuousLinearMap.le_opNorm _ _

end
end SlabHeat3D
