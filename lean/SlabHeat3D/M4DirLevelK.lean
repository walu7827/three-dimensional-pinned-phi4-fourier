import SlabHeat3D.M4DirLevelP
import SlabHeat3D.M4Ret2TranC

/-!
# M4, pr:dir-energy: the correction against the commutator of the second line (`hK`)

The corrected weight `S_n=S_s+\frac1n\mathrm{sym}K_c` (`dir_transport_tenC`) adds to the transport bound
`\sum_hW^{S_n}_h(B^TK_c+K_cB-\frac1n\mathrm{sym}K_c')`; the second line leaves the commutator
`2b_0\sum_hW^{S_s}_h(C_m)`. With the one-leg bound `B^TK_c+K_cB+2b_0C_m\le P` (`corr_leg`) the sum is
`\le\sum_hW^{S_n}_h(P)` up to the change of weight in the commutator term (`sum_wLeg_sub_norm`) and the
derivative `\frac1n\mathrm{sym}K_c'` paid in operator norm (`level_hK`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]

/-- **`hK` of `dir_level_combine`.** -/
theorem level_hK {j : ℕ} {Sn Ss B K K' Cm P : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hSn : Sn.PosSemidef) {c e κ' b0 : ℝ} (hc : 0 ≤ c) (hc1 : 1 ≤ c) (h1 : ‖Sn‖ ≤ c) (h2 : ‖Ss‖ ≤ c)
    (he : ‖Ss-Sn‖ ≤ e) (hb0 : 0 ≤ b0) (hn : 0<n)
    (hX : ∀ y,bil (Bᵀ*K+K*B+(2*b0) • Cm) y y ≤ bil P y y)
    (hK' : ∀ y,|bil (symP K') y y| ≤ κ'*∑ x,y x^2) (Z : Ten (SlabCoord (Site n M)) j) :
    ∑ h,wLeg Sn h (Bᵀ*K+K*B-(1/(n:ℝ)) • symP K') Z+2*b0*∑ h,wLeg Ss h Cm Z ≤
      ∑ h,wLeg Sn h P Z+(1/(n:ℝ))*κ'*∑ h,wLeg Sn h 1 Z+2*b0*(j*(j*c^(j-1)*e*‖Cm‖*‖Z‖^2)) := by
  have m1 : ∀ h,wLeg Sn h (Bᵀ*K+K*B+(2*b0) • Cm) Z ≤ wLeg Sn h P Z := fun h => wLeg_mono_bil hSn hX h Z
  have sw := sum_wLeg_sub_norm hc h2 h1 hc1 Cm Z
  have hw : ∀ h,-(wLeg Sn h (symP K') Z) ≤ κ'*wLeg Sn h 1 Z := fun h =>
    (neg_le_abs _).trans (wLeg_abs_le hSn h hK' Z)
  have e1 : ∀ h,wLeg Sn h (Bᵀ*K+K*B-(1/(n:ℝ)) • symP K') Z=
      wLeg Sn h (Bᵀ*K+K*B+(2*b0) • Cm) Z-2*b0*wLeg Sn h Cm Z-(1/(n:ℝ))*wLeg Sn h (symP K') Z := by
    intro h; simp only [wLeg_sub,wLeg_add,wLeg_smul]; ring
  simp only [e1,sum_sub_distrib]
  have s1 := sum_le_sum fun h (_ : h ∈ univ) => m1 h
  have s3 := sum_le_sum fun h (_ : h ∈ univ) => hw h
  rw [sum_neg_distrib] at s3
  have hn' : (0:ℝ) ≤ 1/(n:ℝ) := by positivity
  have k2 : ‖Ss-Sn‖ ≤ e := he
  have hj : (0:ℝ) ≤ j*c^(j-1)*‖Cm‖*‖Z‖^2 := by positivity
  have sw' : ∑ h,wLeg Ss h Cm Z ≤ ∑ h,wLeg Sn h Cm Z+j*(j*c^(j-1)*e*‖Cm‖*‖Z‖^2) := by
    refine sw.trans ?_
    have : j*c^(j-1)*‖Ss-Sn‖*‖Cm‖*‖Z‖^2 ≤ j*c^(j-1)*e*‖Cm‖*‖Z‖^2 := by gcongr
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg j : (0:ℝ) ≤ j)
    linarith
  have k4 := mul_le_mul_of_nonneg_left sw' (by linarith : (0:ℝ) ≤ 2*b0)
  rw [← mul_sum,← mul_sum]
  rw [← mul_sum] at s3
  have k3' := mul_le_mul_of_nonneg_left s3 hn'
  linarith

end
end SlabHeat3D
