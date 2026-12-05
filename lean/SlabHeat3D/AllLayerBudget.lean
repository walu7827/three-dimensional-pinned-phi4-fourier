import SlabHeat3D.FirstLayerBudget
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

/-- Joint induction for (177) and (183). The previously proved pair
estimate is used over the entire remaining window. Only the new-leg
alternative spends the lower bound on the current duration. -/
theorem all_layer_budget (hc : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) D,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (hr : 0<r) (K : ComplexSlots J 2) (j : ℕ) (hj : 0<j)
    (windows : layerWindows R w r j) (win : (∑ i ∈ range j,R i)≤D) :
    layerSize (layerY U R w K j)≤layerBudget L j*(laterProduct R j*(D₀*layerSize K)) ∧
    ∀ h ∈ Icc (0:ℝ) (D-∑ i ∈ range j,R i),pairAtTime U h (layerY U R w K j)≤
      layerBudget L j*(laterProduct R j*(max A₀ (D₀/Real.sqrt r)*layerSize K)) := by
  obtain ⟨hl,_,hf,ht,_⟩ := layer_rate_bounds (ν:=ν) hg hc
  have s := layer_size_nonneg K
  have d : 0≤D₀ := Real.sqrt_nonneg _
  have m : 0≤max A₀ (D₀/Real.sqrt r) := le_max_of_le_right (by positivity)
  induction j with
  | zero => omega
  | succ j ih =>
    rw [sum_range_succ] at win ⊢
    obtain ⟨pr,hw,unit⟩ := windows j (by omega)
    by_cases z : j=0
    · subst j
      simp only [range_zero,sum_empty,zero_add,later_product_one,one_mul] at win ⊢
      obtain ⟨x,y⟩ := first_layer_budget hν hg he hs hc decay pr win hw K
      refine ⟨x,fun h hh => (y h hh).trans ?_⟩
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) s)
        (layer_budget_pos _ _).le
    have pj : 0<j := by omega
    obtain ⟨le,bw⟩ := unit pj
    have elapsed : 0≤∑ i ∈ range j,R i :=
      sum_nonneg fun i hi => (windows i (by have := mem_range.mp hi; omega)).1.le
    obtain ⟨x,y⟩ := ih pj (layer_windows_mono windows (by omega)) (by linarith)
    have pp := later_product_nonneg R j
    have l := (layer_budget_pos L j).le
    rw [later_product_step R pj,layerY]
    constructor
    · apply (raised_layer_size hν hg he hs pr hc.le
        (fun t h => decay t ⟨h.1,by linarith [h.2]⟩) hw _).trans
      apply le_trans _ (layer_product_step hl pp d s j)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (mul_le_mul ht (time_size_le pr hw bw) (Real.sqrt_nonneg _) hl)
        x (layer_size_nonneg _) (mul_nonneg hl (Real.sqrt_nonneg _))
    · intro h hh
      have q := raised_layer_pair hν hg he hs pr hh.1
        (show h≤(D-∑ i ∈ range j,R i)-R j by linarith [hh.2]) hc
        (fun t a => decay t ⟨a.1,by linarith [a.2]⟩) hw bw _ y
      apply q.trans
      have f : freshCost ν g C*markIntegral (R j) (w j)≤L := by
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right (mark_integral_le pr.le hw bw)
          (fresh_cost_pos hg hc).le).trans hf
      exact layer_pair_step hl pp d s hr le f ht (layer_size_nonneg _) (by positivity) j x le_rfl

end
end SlabHeat3D
