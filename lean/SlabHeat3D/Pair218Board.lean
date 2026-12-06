import SlabHeat3D.Pair218Split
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
open scoped ContDiff Interval
local notation "N" => (n:ℝ)

open Classical
open private past_piece218 from SlabHeat3D.Triple218Integral
variable {l : ℕ} (P Q : RealPoly211) (K : ℕ) (H : SlotLevel n M l 0)
variable {B : ℝ} {w : ℝ → ℂ}
local notation "Y₀" => piece218 W ε P Q K H
local notation "Z₀" => state214 W ε P Q K H w
local notation "newPart" => fun d => part218 W d latest196
local notation "oldPart" => fun d => part218 W d (fun σ e => ¬latest196 σ e)

private theorem split_state218 (hn : 0<n) (cw : Continuous w) (sw : tsupport w ⊆ Ioo 0 B)
    (i : ℕ) (r : ℝ) :
    same218 W (2*(l+i)+3) (Z₀ (i+1) r)=(-ε) •
      (newPart (2*(l+i)+3) (Y₀ w i r)+oldPart (2*(l+i)+3) (Y₀ w i r)) := by
  rcases le_total 0 r with hr|hr
  · rw [piece_state218 W ε P Q K H w hn cw i hr,Complex.ofReal_neg,Complex.ofReal_add,
      Complex.ofReal_one,Complex.ofReal_natCast,neg_smul,map_smul,map_neg,split_pair218,
      neg_smul,smul_neg]
  · rw [past_zero214 W ε P Q K H w sw (i+1) hr,past_piece218 W ε P Q K H w sw i hr,
      map_zero,map_zero,map_zero,add_zero,smul_zero]

/-- Exact identity inside the original clock. The factor from (216)
combines with the prefactor in the third line of (218). -/
theorem split_clock218 (hn : 0<n) (hb : 0≤B) (cw : ContDiff ℝ ∞ w)
    (sw : tsupport w ⊆ Ioo 0 B) (i : ℕ) :
    (N*ε) • read218 p a s B (same218 W (2*(l+i)+3) ∘ Z₀ (i+1))+
      (N*ε^2) • read218 p a s B (newPart (2*(l+i)+3) ∘ Y₀ w i)=
      (-(N*ε^2)) • read218 p a s B (oldPart (2*(l+i)+3) ∘ Y₀ w i) := by
  have c : Continuous (Y₀ w i) := continuous_iff_continuousAt.mpr fun r =>
    (piece_deriv218 W ε P Q K H cw sw i r).continuousAt
  have e : same218 W (2*(l+i)+3) ∘ Z₀ (i+1)=fun r => (-ε) •
      ((newPart (2*(l+i)+3) ∘ Y₀ w i) r+(oldPart (2*(l+i)+3) ∘ Y₀ w i) r) :=
    funext (split_state218 p a s P Q K H hn cw.continuous sw i)
  rw [e,read_smul218 p a s hn,read_add218 p a s hn hb
    ((newPart (2*(l+i)+3)).continuous.comp c) ((oldPart (2*(l+i)+3)).continuous.comp c),
    smul_smul,show N*ε*(-ε)= -(N*ε^2) by ring,smul_add,neg_smul]
  abel

theorem old_clock218 (hn : 0<n) (hb : 0≤B) (cw : ContDiff ℝ ∞ w)
    (sw : tsupport w ⊆ Ioo 0 B) (i : ℕ)
    (small : ε*Real.exp (fullGradeExponent ν 1*(((2*(l+i)+3+3:ℕ):ℝ)+1)^4)≤1/10)
    {δ : ℝ} (dp : 0≤δ)
    (q : ∀ r ∈ Icc (0:ℝ) B,∀ e : MarkLayout (2*(l+i)+3+3) (2*(l+i)+3+1),
      (∃ j : Fin 2,3≤(e (.inl j)).val) → ∀ σ c,
      size193 σ W 0 e c (Y₀ w i r)≤δ ∧ size193 σ W 0 e c (deriv (Y₀ w i) r)≤δ) :
    ‖read218 p a s B (oldPart (2*(l+i)+3) ∘ Y₀ w i)‖≤
      readCost218 B (2*(l+i)+3)*(oldPairCost218 ν (2*(l+i)+3)*δ) := by
  have c : Continuous (Y₀ (deriv w) i) := continuous_iff_continuousAt.mpr fun r =>
    (piece_deriv218 W ε P Q K H (contDiff_infty_iff_deriv.mp cw).2
      (tsupport_deriv_subset.trans sw) i r).continuousAt
  let L := oldPart (2*(l+i)+3)
  refine read_bound218 p a s hn hb small (by unfold oldPairCost218; positivity)
    (L.continuous.comp c) (fun r => L.hasFDerivAt.comp_hasDerivAt r
      (piece_deriv218 W ε P Q K H cw sw i r)) ?_
  intro r hr
  refine ⟨old_bound218 p a s _ (fun e he t => (q r hr e he _ t).1),?_⟩
  change layerSize (L (Y₀ (deriv w) i r))≤_
  rw [←(piece_deriv218 W ε P Q K H cw sw i r).deriv]
  exact old_bound218 p a s _ (fun e he t => (q r hr e he _ t).2)

end
end SlabHeat3D.EulerSum
