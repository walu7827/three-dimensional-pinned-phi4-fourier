import SlabHeat3D.MixedBackwardNodes
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
set_option synthInstance.maxSize 8192

def secondStep (u : ℝ) := (1+u)^(-((7:ℝ)/162))
def secondDecay (u : ℝ) := (1+u)^(-((175:ℝ)/162))

theorem second_balance {u : ℝ} (h : 0≤u) :
    secondStep u^25=secondDecay u ∧
    secondStep u^2*secondDecay u=(1+u)^(-((7:ℝ)/6)) := by
  have p : 0<1+u := by linarith
  unfold secondStep secondDecay
  constructor
  · rw [←Real.rpow_mul_natCast p.le]
    norm_num
  · rw [←Real.rpow_mul_natCast p.le,←Real.rpow_add p]
    norm_num

def secondCost (C D : ℝ) :=
  2*secondNodeCost*(C*(1/2:ℝ)^(-((7:ℝ)/6))+D*26^27)

theorem second_cost_nonneg {C D : ℝ} (c : 0≤C) (d : 0≤D) : 0≤secondCost C D := by
  have := second_node_cost_nonneg
  unfold secondCost
  positivity

/-- R14 (121). All samples stay between zero and the original lag.
Both the difference quotient and Taylor error decay with exponent 175/162. -/
theorem second_backward_decay {u C D : ℝ} (hu : 52≤u) (hc : 0≤C) (hd : 0≤D)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 27 f)
    (values : ∀ s ∈ Icc (0:ℝ) u,|f s|≤C*(1+(u-s))^(-((7:ℝ)/6)))
    (derivs : ∀ s ∈ Icc (0:ℝ) u,|iteratedDeriv 27 f s|≤D) :
    |iteratedDeriv 2 f 0|≤secondCost C D*secondDecay u := by
  have p : 0≤u := by linarith
  have hh : 0<secondStep u := by unfold secondStep; positivity
  have small : secondStep u≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h := second_interpolation hf hh hd
    (fun s hs => derivs s ⟨hs.1,by linarith [hs.2]⟩)
    (F:=C*((1/2:ℝ)^(-((7:ℝ)/6))*(secondStep u^2*secondDecay u))) (by
      intro i
      have a := second_node_mem hh i
      apply (values _ ⟨a.1,by linarith [a.2]⟩).trans
      apply mul_le_mul_of_nonneg_left _ hc
      rw [(second_balance p).2,←Real.mul_rpow (by norm_num : (0:ℝ)≤1/2) (by linarith)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [a.2]) (by norm_num))
  apply le_of_mul_le_mul_left _ (pow_pos hh 2)
  apply h.trans_eq
  rw [mul_pow,show secondStep u^27=secondStep u^2*secondStep u^25 by ring,
    (second_balance p).1]
  unfold secondCost
  ring

end
end SlabHeat3D.EulerSum
