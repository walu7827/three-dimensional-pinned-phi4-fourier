import SlabHeat3D.ResponseReadGap
import SlabHeat3D.ResponseSymbol
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "N" => Fin (n+1)
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4) (hn : 0<n)

/-- The constant of (107) depends on the pinning and the fixed
macroscopic thickness. There is no board or time in this expression. -/
def responseCost (ν ℓ : ℝ) := shortSourceCost ν (1/ℓ)*Real.sqrt 2

theorem response_cost_nonneg (ν ℓ : ℝ) : 0≤responseCost ν ℓ :=
  mul_nonneg (short_source_cost_nonneg _ _) (Real.sqrt_nonneg _)

private theorem ordered_gap (hl : 0<ℓ) {u : N → ℂ} (hu : cMass u=1)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (ab : a≤b) (f : H) :
    ‖responseForm (M:=M) p he s hn hl u hb f-responseForm (M:=M) p he s hn hl u ha f‖≤
      responseCost ν ℓ*Real.sqrt |b-a| * ‖f‖ := by
  have h := response_matrix_gap p he s hn (by positivity : 0≤(n:ℝ)*a/ℓ)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ab (Nat.cast_nonneg n)) hl.le)
    (responseMatrix (M:=M) u f)
  have t : ((n:ℝ)*b/ℓ-n*a/ℓ)/(n+1)≤(1/ℓ)*|b-a| := by
    rw [abs_of_nonneg (sub_nonneg.mpr ab),div_le_iff₀ (by positivity : 0<(n:ℝ)+1)]
    field_simp
    nlinarith
  have k : shortSourceCost ν (((n:ℝ)*b/ℓ-n*a/ℓ)/(n+1))≤shortSourceCost ν (1/ℓ)*Real.sqrt |b-a| := by
    unfold shortSourceCost
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt t) (Real.sqrt_nonneg _)) (norm_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity : 0≤1/ℓ)]
    ring
  exact h.trans ((mul_le_mul k (response_matrix_bound hu f) (Real.sqrt_nonneg _)
    (mul_nonneg (short_source_cost_nonneg _ _) (Real.sqrt_nonneg _))).trans_eq
      (by unfold responseCost; ring))

theorem response_form_gap (hl : 0<ℓ) {u : N → ℂ} (hu : cMass u=1)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (f : H) :
    ‖responseForm (M:=M) p he s hn hl u hb f-responseForm (M:=M) p he s hn hl u ha f‖≤
      responseCost ν ℓ*Real.sqrt |b-a| * ‖f‖ := by
  rcases le_total a b with h|h
  · exact ordered_gap p he s hn hl hu ha hb h f
  rw [norm_sub_rev,abs_sub_comm]
  exact ordered_gap p he s hn hl hu hb ha h f

def responseDual (hl : 0<ℓ) {u : N → ℂ} (hu : cMass u=1) {b : ℝ} (hb : 0≤b) : H →L[ℂ] ℂ :=
  (responseForm (M:=M) p he s hn hl u hb).mkContinuous (responseCost ν ℓ*Real.sqrt b) (fun f => by
    have h := response_form_gap (M:=M) p he s hn hl hu (le_refl 0) hb f
    rw [response_form_zero p he s hn hl,sub_zero,sub_zero,abs_of_nonneg hb] at h
    exact h)

end
end SlabHeat3D
