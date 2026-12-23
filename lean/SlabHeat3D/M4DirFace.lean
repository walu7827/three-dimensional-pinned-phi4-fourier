import SlabHeat3D.M4LayerCoarse
import SlabHeat3D.M4DirBand

/-!
# M4: face weights (directional.tex, le:dir-face)

`D_κ` multiplies layer `l` (counted from the nearest face) by `e^{-κl}`, on one leg. With every
layer of the leg small (`le:gr-layer`), `‖(D_κ)_rZ‖²≤2/(1-e^{-2κ})·sup_l‖E_{r,l}Z‖²`.
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The face weight `D_κ` on one leg. -/
def depthFace (κ : ℝ) : Matrix J J ℝ := diagonal fun z => Real.exp (-κ*(endDepth (jSite z).1:ℝ))

theorem legOp_diag_apply {j : ℕ} (w : J → ℝ) (r : Fin j) (Z : Ten J j) (t : Fin j → J) :
    (legOp (diagonal w) r Z).ofLp t=w (t r)*Z.ofLp t := by
  rw [legOp_apply]
  rw [Finset.sum_eq_single (t r)]
  · simp
  · intro s _ hs; simp [Ne.symm hs]
  · simp

/-- `‖(D_κ)_rZ‖²=∑_le^{-2κd(l)}‖E_{r,l}Z‖²`. -/
theorem faceW_norm_sq {j : ℕ} (κ : ℝ) (r : Fin j) (Z : Ten J j) :
    ‖legOp (depthFace (n:=n) (M:=M) κ) r Z‖^2=
      ∑ l : Fin (n+1),Real.exp (-κ*(endDepth l:ℝ))^2*‖legOp (layerP (n:=n) (M:=M) l) r Z‖^2 := by
  simp_rw [layerP_norm_sq,mul_sum]
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [depthFace,legOp_diag_apply,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [layerSet_mem]
  have : ∀ x : Fin (n+1),((jSite (t r)).1=x)=(x=(jSite (t r)).1) := fun x => propext eq_comm
  simp_rw [this]
  rw [Finset.sum_ite_eq']
  simp only [mem_univ,if_true,Real.norm_eq_abs,sq_abs,mul_pow]

omit [NeZero M] in
/-- `∑_le^{-2κd(l)}≤2/(1-e^{-2κ})`. -/
theorem faceW_mass {κ : ℝ} (hκ : 0<κ) :
    ∑ l : Fin (n+1),Real.exp (-κ*(endDepth l:ℝ))^2 ≤ 2/(1-Real.exp (-2*κ)) := by
  set q := Real.exp (-2*κ)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpt : ∀ l : Fin (n+1),Real.exp (-κ*(endDepth l:ℝ))^2 ≤ q^l.val+q^(n-l.val) := by
    intro l
    have e : Real.exp (-κ*(endDepth l:ℝ))^2=q^(endDepth l) := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]; unfold endDepth
    rcases le_total l.val (n-l.val) with h | h
    · rw [min_eq_left h]; linarith [pow_nonneg hq0 (n-l.val)]
    · rw [min_eq_right h]; linarith [pow_nonneg hq0 l.val]
  have g : ∑ k ∈ range (n+1),q^k ≤ 1/(1-q) := by
    have e := mul_neg_geom_sum q (n+1)
    rw [le_div_iff₀ (by linarith),mul_comm,e]
    linarith [pow_nonneg hq0 (n+1)]
  have s1 : ∑ l : Fin (n+1),q^l.val=∑ k ∈ range (n+1),q^k := Fin.sum_univ_eq_sum_range (fun k => q^k) _
  have s2 : ∑ l : Fin (n+1),q^(n-l.val)=∑ k ∈ range (n+1),q^k := by
    rw [← s1]
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun l => by simp [Fin.val_rev])
  calc _ ≤ ∑ l : Fin (n+1),(q^l.val+q^(n-l.val)) := sum_le_sum fun l _ => hpt l
    _ = _ := by rw [sum_add_distrib,s1,s2]
    _ ≤ 1/(1-q)+1/(1-q) := add_le_add g g
    _ = _ := by ring

/-- **Face weight under the layer bound.** If every layer of leg `r` has `‖E_{r,l}Z‖≤b`, then
`‖(D_κ)_rZ‖²≤2/(1-e^{-2κ})·b²`. -/
theorem faceW_le {j : ℕ} {κ b : ℝ} (hκ : 0<κ) (r : Fin j) (Z : Ten J j)
    (hb : ∀ l : Fin (n+1),‖legOp (layerP (n:=n) (M:=M) l) r Z‖ ≤ b) :
    ‖legOp (depthFace (n:=n) (M:=M) κ) r Z‖^2 ≤ 2/(1-Real.exp (-2*κ))*b^2 := by
  rw [faceW_norm_sq]
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  calc _ ≤ ∑ l : Fin (n+1),Real.exp (-κ*(endDepth l:ℝ))^2*b^2 :=
        sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb l) 2) (sq_nonneg _)
    _ = (∑ l : Fin (n+1),Real.exp (-κ*(endDepth l:ℝ))^2)*b^2 := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (faceW_mass hκ) (sq_nonneg _)
