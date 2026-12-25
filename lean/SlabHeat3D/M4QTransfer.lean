import SlabHeat3D.M4QRows
import SlabHeat3D.Sep194Transfer
import SlabHeat3D.Same220Read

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

local notation "G" => Matrix J J ℝ

/-- **Quantitative row approximation** of every pick of `A`: `r`-near physical rows, all norms
`≤c`, error `≤δ` (the conclusion of `rows_q`). -/
def RowQ (H : Mat) (A : G) (r : ℕ) (c δ : ℝ) : Prop :=
  ∀ b,∃ L : R,near192 id site192 r L ∧ ‖L‖ ≤ c ∧ ‖pick194 A b‖ ≤ c ∧ ‖oldRow192 H L‖ ≤ c ∧
    ‖pick194 A b-oldRow192 H L‖ ≤ δ

/-- The explicit bound of `transfer_q`. -/
def tq (r : ℕ) (c δ b l : ℝ) : ℝ := Real.sqrt (c^2*((2*r+1)^3*(2*(c^2*((2*r+1)^3*2)))))*b+(δ*c+c*δ)*l

theorem transfer_rowq (H : Mat) (e : MarkLayout k d) (K : X) {A B : G} {r : ℕ} {c δ b : ℝ}
    (ha : RowQ H A r c δ) (hb : RowQ H B r c δ) (bp : 0 ≤ b)
    (read : ∀ (u v : Sh) (i j : Bool),cLength (read193 ![u,v] H 0 e ![i,j] K) ≤ b) (u v : Sh) (i j : Bool) :
    cLength (test194 e (pick194 A i) (pick194 B j) u v K) ≤ tq r c δ b (cLength K) := by
  obtain ⟨L,nl,hL,_,hc,eA⟩ := ha i
  obtain ⟨P,np,hP,hB,_,eB⟩ := hb j
  exact transfer_q H e K nl np hL hP hB hc bp eA eB read u v

theorem tq_nonneg {r : ℕ} {c δ b l : ℝ} (bp : 0 ≤ b) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hl : 0 ≤ l) :
    0 ≤ tq r c δ b l := by unfold tq; positivity

/-- **Quantitative `reads_same220`** at one slab: the two-leg readings of `x` and of `x` after the
drift on any leg are bounded by the explicit transfer bound (times `‖C^T‖` on a free leg). -/
theorem reads_q (H : Mat) {A : G} {r : ℕ} {c δ b CL : ℝ} (ha : RowQ H A r c δ)
    (hal : RowQ H (A*(energyDriftMatrix H)ᵀ) r c δ) (hL : ‖(energyDriftMatrix H)ᵀ‖ ≤ CL) (h1 : 1 ≤ CL)
    (bp : 0 ≤ b) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (x : X) (e : MarkLayout k d)
    (read : ∀ (u v : Sh) (i j : Bool),cLength (read193 ![u,v] H 0 e ![i,j] x) ≤ b)
    (h : Fin k) (u v : Sh) (i j : Bool) :
    cLength (test194 e (pick194 A i) (pick194 A j) u v x) ≤ tq r c δ b (cLength x) ∧
      cLength (test194 e (pick194 A i) (pick194 A j) u v (leg194 (energyDriftMatrix H)ᵀ h x)) ≤
        CL*tq r c δ b (cLength x) := by
  have y := transfer_rowq H e x ha ha bp read u v i j
  have tn := tq_nonneg (r:=r) (c:=c) (δ:=δ) (l:=cLength x) bp hc hδ (coeff_nonneg _)
  refine ⟨y,?_⟩
  obtain ⟨q,rfl⟩ := e.surjective h
  cases q with
  | inl f =>
    rcases (show f=0 ∨ f=1 by omega) with rfl | rfl
    · rw [first194]
      exact (transfer_rowq H e x hal ha bp read u v i j).trans (le_mul_of_one_le_left tn h1)
    · rw [last194]
      exact (transfer_rowq H e x ha hal bp read u v i j).trans (le_mul_of_one_le_left tn h1)
  | inr f =>
    exact (free194 _ _ _ _ _ _ _ _).trans (mul_le_mul hL y (coeff_nonneg _) (by linarith))

section rows
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

/-- The norm constant of `rowq_of_cut`. -/
def rowC (ν cA δA δC : ℝ) : ℝ := (cA+δA)*(forwardCost ν 1+δC)*(1+1/ν)+cA

include p a s in
/-- **Cut matrices give `RowQ`.** -/
theorem rowq_of_cut (A Ar Cr : G) {r : ℕ} (nA : near192 site192 site192 r Ar)
    (nC : near192 site192 site192 r Cr) {cA δA δC : ℝ} (hA : ‖A‖ ≤ cA) (eA : ‖A-Ar‖ ≤ δA)
    (eC : ‖shortChart U-Cr‖ ≤ δC) :
    RowQ U A (r+r) (rowC ν cA δA δC) ((δA*forwardCost ν 1+(cA+δA)*δC)*(1+1/ν)) := by
  intro b
  obtain ⟨nl,el⟩ := rows_q p a s A Ar Cr nA nC hA eA eC b
  have fp : 0 ≤ forwardCost ν 1 := (norm_nonneg (shortChart U)).trans (chart_norm192 p a s)
  have hc0 : 0 ≤ cA := (norm_nonneg _).trans hA
  have hd0 : 0 ≤ δA := (norm_nonneg _).trans eA
  have he0 : 0 ≤ δC := (norm_nonneg _).trans eC
  have hAr : ‖Ar‖ ≤ cA+δA := by
    have := norm_sub_le A (A-Ar); rw [sub_sub_cancel] at this; linarith
  have hCr : ‖Cr‖ ≤ forwardCost ν 1+δC := by
    have := norm_sub_le (shortChart U) (shortChart U-Cr); rw [sub_sub_cancel] at this
    have := chart_norm192 (n:=n) (M:=M) p a s
    linarith
  have hL : ‖pick194 (Ar*Cr) b‖ ≤ (cA+δA)*(forwardCost ν 1+δC) :=
    (pick_norm194 _ _).trans ((l2_opNorm_mul _ _).trans
      (mul_le_mul hAr hCr (norm_nonneg _) (by positivity)))
  have one : 1 ≤ 1+1/ν := le_add_of_nonneg_right (by positivity)
  have big : (cA+δA)*(forwardCost ν 1+δC) ≤ (cA+δA)*(forwardCost ν 1+δC)*(1+1/ν) :=
    le_mul_of_one_le_right (by positivity) one
  refine ⟨_,nl,?_,?_,?_,el⟩
  · unfold rowC; linarith
  · have : 0 ≤ (cA+δA)*(forwardCost ν 1+δC)*(1+1/ν) := by positivity
    exact (pick_norm194 _ _).trans (hA.trans (by unfold rowC; linarith))
  · refine ((l2_opNorm_mul _ _).trans (mul_le_mul hL (chart_inverse_norm192 p a s) (norm_nonneg _)
      (by positivity))).trans ?_
    unfold rowC; linarith

include p a s in
/-- **Quantitative `selected_small220`** at one slab and any degree `k+3`. -/
theorem selected_q {j : ℕ} {r : ℕ} {c δ b CL : ℝ}
    (ha : RowQ U (shortChart U⁻¹) r c δ) (hal : RowQ U (shortChart U⁻¹*(energyDriftMatrix U)ᵀ) r c δ)
    (hL : ‖(energyDriftMatrix U)ᵀ‖ ≤ CL) (h1 : 1 ≤ CL) (bp : 0 ≤ b) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (x : ComplexSlots J (j+3))
    (read : ∀ e : MarkLayout (j+3) (j+1),∀ (u v : Sh) (i c : Bool),cLength (read193 ![u,v] U 0 e ![i,c] x) ≤ b) :
    layerSize (selectedDrift U U⁻¹ x) ≤
      (j+3:ℕ)^2*((1+1/ν)^2*(2*(CL*tq r c δ b (cLength x)/Real.sqrt (slabVolume n M)))) := by
  have vp : 0 ≤ Real.sqrt (slabVolume n M) := Real.sqrt_nonneg _
  have tn := tq_nonneg (r:=r) (c:=c) (δ:=δ) (l:=cLength x) bp hc hδ (coeff_nonneg _)
  refine selected194 (k:=j+2) p a s x (by positivity) (fun i e => displaced194 U e (driftLeg U i x)
    (fun u v b' c' => div_le_div_of_nonneg_right ?_ vp) _ _)
  exact (reads_q U ha hal hL h1 bp hc hδ x e (read e) i u v b' c').2

end rows

end
end SlabHeat3D.EulerSum
