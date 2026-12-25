import SlabHeat3D.M4TestFun

/-!
# M4: the test functional is the reading of the polynomial

growing.tex reads the trial through `⟨x,O_j·⟩`. For any (not necessarily symmetric) real tensor
`W` of degree `j=2k+2`, `⟨x,O_jW⟩=j!\,\mathrm{testF}(W)` with the true Gram operator
(`testF_obs`): `O_j` sees only `\mathrm{Sym}W` (`slot_observable_sym`) and `pair_gram_k` reads it.
Hence the bound `|⟨x,O_j𝖢_jY⟩|≤δ‖Y‖` of le:gr-weak (`slab_gr_weak`) is the hypothesis
`|φ(𝖢Y)|≤δ/j!·‖Y‖` of `gr_loc_second` for `φ=testF` (`testF_cSum`).
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin Matrix Tensor EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "H" => Lp ℝ 2 (gibbs n M 1 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) one_pos zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "O" => slotObservable one_pos zero_le_one hε

/-- **`⟨x,O_jW⟩=j!\,\mathrm{testF}(W)`** for every real tensor `W` of degree `j=2k+2`. -/
theorem testF_obs (m k : ℕ) (hk : k ≤ m) {r : ℝ}
    {Ok : symmetricTensors J (2*k+1+1) →ₗ[ℂ] (Ph → ℂ)} {Ek Qk}
    (hD : DiagonalGradeEstimate (U) 1 1 ε r Ok Ek Qk) (W : Ten J (2*k+2))
    (x : PS (2*(m+1))) {h : SlotArray J (2*k+2)} (hh : SlotSymmetric h)
    (e : (O (U) h).val=((GR m ⟨k+1,by omega⟩ x : PS (2*(m+1))) : H)) :
    ⟪(x : H),(O (U) W.ofLp).val⟫_ℝ=((2*k+2).factorial:ℝ)*testF Ek h W := by
  rw [← slot_observable_sym one_pos zero_le_one hε (U) W.ofLp]
  exact pair_gram_k one_pos zero_le_one hε m k hk hD (slot_sym_symmetric W.ofLp)
    (gradePS hε hs m k hk (slotSym W.ofLp)) rfl x hh e

/-- **The weak bound as the hypothesis of `gr_loc_second`.** -/
theorem testF_cSum (m k : ℕ) (hk : k ≤ m) {r : ℝ}
    {Ok : symmetricTensors J (2*k+1+1) →ₗ[ℂ] (Ph → ℂ)} {Ek Qk}
    (hD : DiagonalGradeEstimate (U) 1 1 ε r Ok Ek Qk)
    (x : PS (2*(m+1))) {h : SlotArray J (2*k+2)} (hh : SlotSymmetric h)
    (e : (O (U) h).val=((GR m ⟨k+1,by omega⟩ x : PS (2*(m+1))) : H)) {δ : ℝ}
    (weak : ∀ Y : Ten J (2*k+2),
      |⟪(x : H),(O (U) (cSum (energyDriftMatrix (U))ᵀ Y).ofLp).val⟫_ℝ| ≤ δ*‖Y‖) (Y : Ten J (2*k+2)) :
    |testF Ek h (cSum (energyDriftMatrix (U))ᵀ Y)| ≤ δ/((2*k+2).factorial:ℝ)*‖Y‖ := by
  have hf : (0:ℝ)<((2*k+2).factorial:ℝ) := by exact_mod_cast (2*k+2).factorial_pos
  have w := weak Y
  rw [testF_obs hε hs m k hk hD _ x hh e,abs_mul,abs_of_pos hf] at w
  rw [div_mul_eq_mul_div,le_div_iff₀ hf]
  linarith

end
end SlabHeat3D
