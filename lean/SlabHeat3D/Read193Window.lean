import SlabHeat3D.Read193Step
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k d l : ℕ} [NeZero M]

/-- Preserve the actual time already used by the labelled path. -/
def elapsed193 (B : ℝ) (n j : ℕ) := ∑ i ∈ range j,growingWindows B n i

theorem elapsed193_succ (B : ℝ) (n j : ℕ) :
    elapsed193 B n (j+1)=elapsed193 B n j+growingWindows B n j :=
  sum_range_succ _ _

theorem elapsed193_le {B : ℝ} (hb : 0<B) (n j : ℕ) :
    elapsed193 B n j≤(B+1)*n := by
  cases j with
  | zero => simp [elapsed193]; positivity
  | succ j =>
    unfold elapsed193
    rw [←sum_erase_add _ _ (mem_range.mpr (Nat.succ_pos j)),growingWindows]
    linarith [growing_total B n j]

theorem window193 {B : ℝ} (hb : 0<B) (hn : 0<n) (j : ℕ) (ξ : ℝ) :
    let r := growingWindows B n
    0<r j ∧ 0≤elapsed193 B n j ∧ (0<j → r j≤n) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 (r j)),‖paperWeights r (fun _ => 1) ξ j t‖≤1 := by
  have pos (i : ℕ) : 0<growingWindows B n i := by
    cases i <;> rw [growingWindows] <;> positivity
  refine ⟨pos j,sum_nonneg (fun i _ => (pos i).le),?_,?_⟩
  · intro h
    cases j with
    | zero => omega
    | succ i =>
      rw [growingWindows]
      apply mul_le_of_le_one_right (Nat.cast_nonneg _)
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold windowExponent windowRatio; positivity))
  · cases j with
    | zero => simp [paperWeights,port_phase_unit]
    | succ i => exact paper_weight_unit _ _ (Nat.succ_pos _) (pos _)

def cost193 (ν C B : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => 13*freshCost ν 1 C*(threeCost ν C*Real.sqrt (B+1))^j+
      threeCost ν C*cost193 ν C B j

theorem cost193_nonneg {C : ℝ} (hc : 0<C) (ν B : ℝ) (j : ℕ) : 0≤cost193 ν C B j := by
  have a : 0≤threeCost ν C := Real.sqrt_nonneg _
  have b := fresh_cost_pos (ν:=ν) zero_le_one hc
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [cost193]; positivity

end
end SlabHeat3D.EulerSum
