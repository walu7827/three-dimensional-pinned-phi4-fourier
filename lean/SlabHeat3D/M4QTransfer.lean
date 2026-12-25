import SlabHeat3D.M4QRows
import SlabHeat3D.Sep194Transfer

/-!
# M4: quantitative two-leg transfer

Quantitative form of the R22 step `transfer194` at one fixed slab: the two prescribed rows are
replaced by `r`-near physical rows (`rows_q`), the near rows are read through the box
(`box194`, `(2r+1)^3` shifts) and the replacement costs the row errors (`replace194`). No limit in
`n` and no choice of radius: the bound is explicit in `r`, the row errors `δ` and the reading
bound `b` (`transfer_q`). With `r=n^{1/10000}` and `δ≤e^{-cr}` this is the growing-degree
statement needed in growing.tex le:gr-identities.
-/

namespace SlabHeat3D.EulerSum
open Finset Matrix
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M k d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "R" => Matrix I J ℝ
local notation "X" => ComplexSlots J k
local notation "Sh" => Equiv.Perm I

theorem box192_card (r : ℕ) : ((box192 r).card:ℝ)=(2*r+1)^3 := by
  simp only [box192,card_product,Int.card_Icc]
  have : ((r:ℤ)+1-(-(r:ℤ))).toNat=2*r+1 := by omega
  rw [this]; push_cast; ring

/-- **Quantitative transfer.** -/
theorem transfer_q (H : Mat) (e : MarkLayout k d) (K : X) {A B L P : R} {r : ℕ}
    (nl : near192 id site192 r L) (np : near192 id site192 r P) {c f δ b : ℝ}
    (hL : ‖L‖ ≤ c) (hP : ‖P‖ ≤ c) (hB : ‖B‖ ≤ f) (hc : ‖oldRow192 H L‖ ≤ c) (bp : 0 ≤ b)
    (eA : ‖A-oldRow192 H L‖ ≤ δ) (eB : ‖B-oldRow192 H P‖ ≤ δ)
    (read : ∀ (u v : Sh) (i j : Bool),cLength (read193 ![u,v] H 0 e ![i,j] K) ≤ b) (u v : Sh) :
    cLength (test194 e A B u v K) ≤
      Real.sqrt (c^2*((2*r+1)^3*(2*(c^2*((2*r+1)^3*2)))))*b+(δ*f+c*δ)*cLength K := by
  have loc := box194 H e K nl np hL hP bp read u v
  rw [box192_card] at loc
  exact (replace194 e eA eB hc hB u v K).trans (add_le_add_left loc _ |>.trans_eq' rfl |>.trans
    (by linarith))

end
end SlabHeat3D.EulerSum
