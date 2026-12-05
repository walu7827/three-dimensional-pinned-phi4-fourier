import SlabHeat3D.MarkedTimeScale
import SlabHeat3D.NodeRemainder
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set

def backwardCost (C D : ℝ) :=
  nodeCost*(C*(1/2:ℝ)^(-((7:ℝ)/6))+D*12^13)

theorem backward_cost_nonneg {C D : ℝ} (hc : 0≤C) (hd : 0≤D) :
    0≤backwardCost C D := by
  unfold backwardCost
  exact mul_nonneg node_cost_nonneg (by positivity)

/-- R10 (83). All thirteen sample lags lie in the original
crossing window, even when u is its right endpoint. -/
theorem backward_decay {u C D : ℝ} (hu : 24≤u) (hc : 0≤C) (hd : 0≤D)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 13 f)
    (values : ∀ s ∈ Icc (0:ℝ) u,|f s|≤C*(1+(u-s))^(-((7:ℝ)/6)))
    (derivs : ∀ s ∈ Icc (0:ℝ) u,|iteratedDeriv 13 f s|≤D) :
    |deriv f 0|≤backwardCost C D*markDecay u := by
  have p : 0≤u := by linarith
  have hh := backward_step_pos p
  have h := backward_interpolation hf hh hd
    (fun s hs => derivs s ⟨hs.1,by linarith [(backward_window hu hs).1]⟩)
    (F:=C*((1/2:ℝ)^(-((7:ℝ)/6))*(backwardStep u*markDecay u))) (by
      intro i
      have a := backward_node_mem hh i
      have b := backward_window hu a
      exact (values _ ⟨a.1,by linarith [b.1]⟩).trans (mul_le_mul_of_nonneg_left b.2.2 hc))
  apply le_of_mul_le_mul_left _ hh
  apply h.trans_eq
  rw [mul_pow,pow_succ (backwardStep u) 12,(backward_step_balance p).1]
  unfold backwardCost
  ring
end
end SlabHeat3D
