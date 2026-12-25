import SlabHeat3D.M4DirLevelRetSlab
import SlabHeat3D.M4DirLevelSlab

/-!
# M4, pr:dir-energy: the second line as the input `hS` of one level

`level_hS` turns the rise identity and the return reading into `R_n\le b_0\sum_h(W_h(Q)+W_h(C_m))+…`.
When the reading error is itself a symbol `\sum_hW_h(ζ'I+C'E_R)` (`ret2_slab`), it moves into the
return symbol `Q'=Q+ζ'I+C'E_R` (`level_hS_shift`), to be absorbed by the strict symbol
(`level_hPP_shift`) (`level_hS_ret`).
-/

namespace SlabHeat3D
open Matrix Finset FiniteMin Tensor EulerSum
open scoped Matrix.Norms.L2Operator

variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

/-- **The second line as `hS`**, its reading error moved into the return symbol. -/
theorem level_hS_ret {j : ℕ} {Ss : Matrix J J ℝ} (x : Ten J j) (G : Ten J j →L[ℝ] Ten J j)
    (Y : Fin j → Ten J j) (hY : ∀ h W,wLeg Ss h W x=inner ℝ (Y h) (legOp W h (Y h)))
    {κ : Type} [Fintype κ] (q : κ → Matrix J J ℝ) (Cm : Matrix J J ℝ)
    {Rn Rs b0 Er Esw ζ' C' : ℝ} (R : ℕ) (hb0 : 0 ≤ b0) (hsw : |Rn-Rs| ≤ Esw)
    (h1 : Rs ≤ b0*inner ℝ x (G x)+Er)
    (h2 : |inner ℝ (G x) x-6*∑ h,(∑ r,inner ℝ (legOp (q r) h (Y h)) (Y h)+inner ℝ (Y h) (legOp Cm h (Y h)))| ≤
      ∑ h,wLeg Ss h (ζ' • (1 : Matrix J J ℝ)+C' • faceBand (n:=n) (M:=M) R) x) :
    Rn ≤ b0*∑ h,(wLeg Ss h ((6:ℝ) • ∑ r,q r+(ζ' • (1 : Matrix J J ℝ)+C' • faceBand (n:=n) (M:=M) R)) x+
      wLeg Ss h ((6:ℝ) • Cm) x)+(Er+Esw) := by
  have k1 := level_hS x G Y hY q Cm hb0 hsw h1 h2
  have k2 := level_hS_shift (E'r:=0) x R hb0 k1 (by rw [add_zero])
  simpa using k2

end SlabHeat3D
