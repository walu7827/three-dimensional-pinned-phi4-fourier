import SlabHeat3D.M4WeakTest2

/-!
# M4: `WeakAt` is monotone in its constants

`WeakAt.mono`: if `0\le δ\le δ'` and `C_0\le C_0'`, `WeakAt … δ C_0` gives `WeakAt … δ' C_0'`.
The assembly produces `δ=(a+e)/(B_*s+e)` and `C_0=(B_*s+e)/ι`; the paper's (weak) asks for
`δ\le e^{-ck}` and a constant `C` independent of `k`.
-/

namespace SlabHeat3D
open MeasureTheory Function SlabHeat3D.FiniteMin Set
open scoped InnerProductSpace
noncomputable section

variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)

theorem WeakAt.mono {m : ℕ} {c δ δ' C₀ C₀' : ℝ} (h : WeakAt (n:=n) (M:=M) hν hg hε hs m c δ C₀)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ δ') (hC0 : 0 ≤ C₀) (hC : C₀ ≤ C₀') : WeakAt (n:=n) (M:=M) hν hg hε hs m c δ' C₀' := by
  intro F hF x
  refine (h F hF x).trans ?_
  have h1 := norm_nonneg (lamInvV (n:=n) (M:=M) hν hg hε m c x)
  have h3 := norm_nonneg F
  have e1 : δ*‖lamInvV (n:=n) (M:=M) hν hg hε m c x‖ ≤ δ'*‖lamInvV (n:=n) (M:=M) hν hg hε m c x‖ :=
    mul_le_mul_of_nonneg_right hδ h1
  have e2 : 0 ≤ δ*‖lamInvV (n:=n) (M:=M) hν hg hε m c x‖ := mul_nonneg hδ0 h1
  calc C₀*‖F‖*(δ*‖lamInvV (n:=n) (M:=M) hν hg hε m c x‖+_) ≤ C₀*‖F‖*(δ'*‖lamInvV (n:=n) (M:=M) hν hg hε m c x‖+_) :=
        mul_le_mul_of_nonneg_left (add_le_add e1 le_rfl) (mul_nonneg hC0 h3)
    _ ≤ C₀'*‖F‖*(δ'*‖lamInvV (n:=n) (M:=M) hν hg hε m c x‖+_) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC h3)
          (add_nonneg (mul_nonneg (hδ0.trans hδ) h1) (norm_nonneg _))

end
end SlabHeat3D
