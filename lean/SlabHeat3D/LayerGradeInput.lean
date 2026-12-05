import SlabHeat3D.UnequalWindows
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
open Set
variable {R : ℕ → ℝ} {w : ℕ → ℝ → ℂ} {C D r : ℝ}
local notation "L" => layerRate ν g C
local notation "A₀" => markIntegral (R 0) (w 0)
local notation "D₀" => timeSize (R 0) (w 0)

theorem layer_symmetric (B : Mat) (K : ComplexSlots J 2) {j : ℕ} (hj : 0<j)
    (windows : layerWindows R w r j) : layerY B R w K j ∈ symmetricTensors J (layerPred j+1) := by
  cases j with
  | zero => omega
  | succ j =>
    have hw := (windows j (by omega)).2.1
    rw [layerY]
    change ∀ (p : Equiv.Perm (Fin (layerPred j+3))) (v : Fin (layerPred j+3) → J),
      layerIntegral B (R j) (w j) (complexRaise B⁻¹ (layerY B R w K j)) (slotPerm p v)=
      layerIntegral B (R j) (w j) (complexRaise B⁻¹ (layerY B R w K j)) v
    intro p v
    have eq : complexRaise B⁻¹ (layerY B R w K j) ∘ slotPerm p=
        complexRaise B⁻¹ (layerY B R w K j) := by
      funext t
      simp only [Function.comp_apply,complexRaise,slot_raise_symmetric B⁻¹ _ p t]
    have a := layer_permute B hw (complexRaise B⁻¹ (layerY B R w K j)) p
    rw [eq] at a
    exact congrFun a.symm v

/-- Inputs to the two terms on the right of (176), with the very
same Y as in the next rise. The first layer keeps the sharper A. -/
theorem layer_grade_inputs {B : Mat} {c : ℝ} (control : LayerControl B D c)
    (K : ComplexSlots J 2) {j : ℕ} (hj : 0<j) (hr : 0<r)
    (windows : layerWindows R w r j) (win : (∑ i ∈ range j,R i)≤D) :
    let Y := layerY B R w K j
    let F := layerFactor c j*laterProduct R j*layerSize K
    pairAtZero B⁻¹ Y≤F*(if j=1 then A₀ else A₀+D₀/Real.sqrt r) ∧ layerSize Y≤F*D₀ := by
  intro Y F
  obtain ⟨x,y⟩ := control R w K j r hj hr windows win
  have a := mark_integral_nonneg (R 0) (w 0)
  have d : 0≤D₀ := Real.sqrt_nonneg _
  have b : (if j=1 then A₀ else max A₀ (D₀/Real.sqrt r))≤
      (if j=1 then A₀ else A₀+D₀/Real.sqrt r) := by
    split
    · exact le_rfl
    · exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left a)
  constructor
  · rw [←pair_time_zero]
    apply (y 0 ⟨le_rfl,sub_nonneg.mpr win⟩).trans
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right b (layer_size_nonneg K)) (later_product_nonneg _ _))
      (layer_factor_pos _ _).le).trans_eq (by unfold F; ring)
  · exact ((le_add_of_nonneg_right (layer_size_nonneg _)).trans x).trans_eq (by unfold F; ring)

end
end SlabHeat3D
