import SlabHeat3D.Triple218Time
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
open scoped ContDiff
variable {l : ℕ} (P Q : RealPoly211) (K : ℕ) (H : SlotLevel n M l 0)
local notation "Y₀" => piece218 W ε P Q K H
local notation "E₀" => tripleError218 W ε P Q K H

private theorem apply_triple218 (hn : 0<n) (i : ℕ) {r δ : ℝ} (hr : 0≤r)
    {w : ℝ → ℂ} (cw : Continuous w)
    (q : ∀ e : MarkLayout (2*(l+i)+3+3) (2*(l+i)+3+1),
      (∃ j : Fin 2,3≤(e (.inl j)).val) → ∀ σ c,size193 σ W 0 e c (Y₀ w i r)≤δ) :
    layerSize (E₀ w i r)≤ε*(tripleCost218 ν (2*(l+i)+3)*δ) := by
  rw [tripleError218,piece_state218 W ε P Q K H w hn cw i hr,
    Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast]
  exact triple_bound218 p a s (Y₀ w i r) q

theorem triple_board218 (hn : 0<n) {B : ℝ} (hb : 0≤B)
    {w : ℝ → ℂ} (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B)
    (i : ℕ) {δ : ℝ} (dp : 0≤δ)
    (q : ∀ r ∈ Icc (0:ℝ) B,∀ e : MarkLayout (2*(l+i)+3+3) (2*(l+i)+3+1),
      (∃ j : Fin 2,3≤(e (.inl j)).val) → ∀ σ c,
      size193 σ W 0 e c (Y₀ w i r)≤δ ∧ size193 σ W 0 e c (deriv (Y₀ w i) r)≤δ) :
    gradeH1218 B (E₀ w i)≤
      timeFactor218 B (2*(l+i)+4)*(ε*(tripleCost218 ν (2*(l+i)+3)*δ)) := by
  refine triple_grade218 W ε P Q K H hb cw sw i
    (mul_nonneg a (mul_nonneg (tripleCost_nonneg218 ..) dp)) ?_
  intro r hr
  refine ⟨apply_triple218 p a s P Q K H hn i hr.1 cw.continuous
    (fun e he σ c => (q r hr e he σ c).1),
    apply_triple218 p a s P Q K H hn i hr.1 (cw.continuous_deriv (by simp)) ?_⟩
  intro e he σ c
  rw [←(piece_deriv218 W ε P Q K H cw sw i r).deriv]
  exact (q r hr e he σ c).2

end
end SlabHeat3D.EulerSum
