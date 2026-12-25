import SlabHeat3D.M4CoarseInst
import SlabHeat3D.QuantPeak

/-!
# M4: the rise cost with the quantitative decay constant

growing.tex, proof of le:gr-coarse: "The open-slab propagation up to time `(2B_*+2)n` costs
`e^{C(1+B_*)}`". The decay constant `C` of `rec_slab_coarse` enters the rise cost through
`riseQ ν C`, which is affine in `C` (`riseQ_le`). With `C=e^{c(1+B)}` from
`slab_position_decay_q` and `B,R≤k+1`, the rise cost is still `e^{C'(1+k^2u_*)}`
(`rise_cost_quant`).
-/

namespace SlabHeat3D
open Filter
noncomputable section

variable {ν : ℝ}

theorem newLegCost_le (C : ℝ) : newLegCost ν 1 C ≤ newLegCost ν 1 1*max 1 C := by
  have m1 : (1:ℝ) ≤ max 1 C := le_max_left _ _
  have mC : C ≤ max 1 C := le_max_right _ _
  have n0 := node_cost_nonneg
  have d1 := drift_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have x0 : (0:ℝ) ≤ (1/2:ℝ)^(-((7:ℝ)/6)) := by positivity
  have D0 : (0:ℝ) ≤ driftCost ν 1^13*(1/ν^2)*12^13 := by positivity
  have E0 : (0:ℝ) ≤ (driftCost ν 1*(1/ν^2))/markDecay 24 :=
    div_nonneg (by positivity) (mark_decay_pos (by norm_num)).le
  unfold newLegCost backwardCost
  set m := max 1 C
  have h1 : nodeCost*(C*(1/2:ℝ)^(-((7:ℝ)/6))) ≤ nodeCost*((1:ℝ)*(1/2:ℝ)^(-((7:ℝ)/6)))*m := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mC x0) n0; nlinarith
  have h2 : nodeCost*(driftCost ν 1^13*(1/ν^2)*12^13) ≤ nodeCost*(driftCost ν 1^13*(1/ν^2)*12^13)*m := by
    have := mul_nonneg n0 D0; nlinarith
  have h3 : (driftCost ν 1*(1/ν^2))/markDecay 24 ≤ (driftCost ν 1*(1/ν^2))/markDecay 24*m := by nlinarith
  nlinarith

theorem momentumCost_le (C : ℝ) : EulerSum.momentumCost44 ν C ≤ EulerSum.momentumCost44 ν 1*max 1 C := by
  have m1 : (1:ℝ) ≤ max 1 C := le_max_left _ _
  have mC : C ≤ max 1 C := le_max_right _ _
  have n0 := EulerSum.second_node_cost_nonneg
  have d1 := drift_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have x0 : (0:ℝ) ≤ (1/2:ℝ)^(-((7:ℝ)/6)) := by positivity
  have D0 : (0:ℝ) ≤ driftCost ν 1^27*(1/ν^2)*26^27 := by positivity
  have sd : 0 < EulerSum.secondDecay 52 := by unfold EulerSum.secondDecay; positivity
  have E0 : (0:ℝ) ≤ (driftCost ν 1^2*(1/ν^2))/EulerSum.secondDecay 52 := div_nonneg (by positivity) sd.le
  unfold EulerSum.momentumCost44 EulerSum.secondCost
  set m := max 1 C
  have h1 : 2*EulerSum.secondNodeCost*(C*(1/2:ℝ)^(-((7:ℝ)/6))) ≤ 2*EulerSum.secondNodeCost*((1:ℝ)*(1/2:ℝ)^(-((7:ℝ)/6)))*m := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mC x0) (show 0 ≤ 2*EulerSum.secondNodeCost by positivity)
    nlinarith
  have h2 : 2*EulerSum.secondNodeCost*(driftCost ν 1^27*(1/ν^2)*26^27) ≤ 2*EulerSum.secondNodeCost*(driftCost ν 1^27*(1/ν^2)*26^27)*m := by
    have := mul_nonneg (show 0 ≤ 2*EulerSum.secondNodeCost by positivity) D0; nlinarith
  have h3 : (driftCost ν 1^2*(1/ν^2))/EulerSum.secondDecay 52 ≤ (driftCost ν 1^2*(1/ν^2))/EulerSum.secondDecay 52*m := by nlinarith
  nlinarith

/-- **`riseQ` is affine in the decay constant.** -/
theorem riseQ_le {C : ℝ} (hC : 0 < C) : riseQ ν C ≤ riseQ ν 1*max 1 C := by
  have a := newLegCost_le (ν:=ν) C
  have b := momentumCost_le (ν:=ν) C
  have m1 : (1:ℝ) ≤ max 1 C := le_max_left _ _
  have M : EulerSum.mixedCost44 ν C ≤ EulerSum.mixedCost44 ν 1*max 1 C := by
    unfold EulerSum.mixedCost44
    refine max_le (a.trans ?_) (b.trans ?_)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have p0 : 0 ≤ 4*(2*(physRowConst ν*physRowConst ν)*13) := by have := physRowConst_nonneg ν; positivity
  unfold riseQ
  have := mul_le_mul_of_nonneg_left M p0
  nlinarith

/-- **The rise cost with `Q≤e^{C_Q(1+k)}`.** -/
theorem rise_cost_quant {n : ℕ} {Q b C2 R CQ : ℝ} (hQ : 0 ≤ Q) (hQe : Q ≤ Real.exp (CQ*(1+(cutDegree n:ℝ))))
    (hCQ : 0 ≤ CQ) (hb : 0 ≤ b) (hC2 : 0 ≤ C2)
    (hR0 : 0 ≤ R) (hR : R ≤ (cutDegree n:ℝ)+1) {i : ℕ} (hi : (i:ℝ) ≤ C2*(1+(cutDegree n:ℝ))) :
    (2*(i:ℝ)+4)*Real.sqrt (b*Q*R) ≤
      Real.exp ((2*(2*C2+4+b+CQ))*(1+(cutDegree n:ℝ)^2*cutU n)) := by
  set k := (cutDegree n:ℝ)
  have k0 : 0 ≤ k := Nat.cast_nonneg _
  have a1 : 2*(i:ℝ)+4 ≤ Real.exp ((2*C2+4)*(1+k)) := by
    have : 2*(i:ℝ)+4 ≤ (2*C2+4)*(1+k) := by nlinarith
    linarith [Real.add_one_le_exp ((2*C2+4)*(1+k))]
  have a2 : Real.sqrt (b*R) ≤ Real.exp (b*(1+k)) := by
    have : b*R ≤ b*(1+k) := mul_le_mul_of_nonneg_left (by linarith) hb
    have h1 : Real.sqrt (b*R) ≤ 1+b*R := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [show 0 ≤ b*R by positivity]
    linarith [Real.add_one_le_exp (b*(1+k))]
  have a3 : Real.sqrt Q ≤ Real.exp (CQ*(1+k)) := by
    have e1 : 1 ≤ Real.exp (CQ*(1+k)) := Real.one_le_exp (by positivity)
    refine (Real.sqrt_le_sqrt hQe).trans ?_
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have e : Real.sqrt (b*Q*R) = Real.sqrt (b*R)*Real.sqrt Q := by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  rw [e]
  have h := mul_le_mul a1 (mul_le_mul a2 a3 (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add,← Real.exp_add] at h
  refine h.trans (Real.exp_le_exp.2 ?_)
  have := one_add_k_le n
  have c0 : 0 ≤ 2*C2+4+b+CQ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this c0]

end
end SlabHeat3D
