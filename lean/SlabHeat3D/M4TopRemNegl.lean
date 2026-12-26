import SlabHeat3D.M4LevelRemNegl

/-!
# M4: the remainder of the top level inequality is negligible

The top level of `level_slab` (weight `S_s`, no rise) has the remainder of the other levels without the
terms carrying `e=κ_e/n`: `(…)\sum_h‖(D_b)_h𝖢_jZ‖^2+2b_0c^j‖Z‖ρ`. It is at most the same `levelRemB`
(`top_rem_le`), hence negligible along slab sequences by `negl_levelRemB`. This is the input `hη2`
of `interval_energy`.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum
open scoped Matrix.Norms.L2Operator

variable {n M : ℕ} [NeZero M]

theorem top_rem_le (i : ℕ) {B Cm : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (Z Pz : Ten (SlabCoord (Site n M)) (2*i+4))
    {τ K nε δ Cf D0 b0 κe KC KX F Fc ρ ρ0 P bF : ℝ} (hτ : 0 ≤ τ) (hK : 0 ≤ K) (hnε : 0 ≤ nε) (hδ : 0 < δ)
    (hCf : 0 ≤ Cf) (hD0 : 0 ≤ D0) (hb0 : 0 ≤ b0) (hκe : 0 ≤ κe) (hn : 0 ≤ (n:ℝ)) (hKX : 0 ≤ KX) (hbF : 0 ≤ bF)
    (hF : ‖Z‖ ≤ F) (hFc : ‖cSum B Z‖ ≤ Fc) (hρ0 : 0 ≤ ρ0) (hρ : ρ0 ≤ ρ) (hP : ‖Pz‖ ≤ P) (hC : ‖Cm‖ ≤ KC) :
    (τ*K*(nε+1+1/δ)*(7/4:ℝ)^(2*i+4-1)*Cf+D0*(7/4:ℝ)^(2*i+4-1))*
        (∑ h,‖legOp (depthFace (n:=n) (M:=M) bF) h (cSum B Z)‖^2)+
      2*b0*((7/4:ℝ)^(2*i+4) * ‖Z‖ * ρ0) ≤
    levelRemB i n τ K nε δ Cf D0 b0 κe KC KX F Fc ρ P := by
  have h := level_rem_le i (Cm:=Cm) Z Pz hτ hK hnε hδ hCf hD0 hb0 hκe hn hKX hbF hF hFc hρ0 hρ hP hC
  have he : 0 ≤ κe/n := div_nonneg hκe hn
  have hj : (0:ℝ) ≤ ((2*i+4:ℕ):ℝ) := Nat.cast_nonneg _
  have a1 : 0 ≤ (2*i+4:ℕ)*(κe/n)*(7/4:ℝ)^(2*i+4-1) * ‖Z‖ * ‖Pz‖ := by positivity
  have a2 : 0 ≤ 2*b0*((2*i+4:ℕ)*((2*i+4:ℕ)*(7/4:ℝ)^(2*i+4-1)*(κe/n) * ‖(6:ℝ) • Cm‖ * ‖Z‖^2)) := by positivity
  have a3 : 0 ≤ (2*i+4:ℕ)*((2*i+4:ℕ)*(7/4:ℝ)^(2*i+4-1)*(κe/n)*KX * ‖Z‖^2) := by positivity
  have a4 : 0 ≤ 2*b0*((2*i+4:ℕ)*(κe/n)*(7/4:ℝ)^(2*i+4-1) * ‖Z‖ * ‖Pz‖) := mul_nonneg (by positivity) a1
  nlinarith

end SlabHeat3D
