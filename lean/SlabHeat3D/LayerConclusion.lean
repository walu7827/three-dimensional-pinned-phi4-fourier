import SlabHeat3D.AllLayerBudget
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

def layerFactor (c : ℝ) (j : ℕ) := Real.exp (c*((j:ℝ)+1)^6)

theorem layer_factor_pos (c : ℝ) (j : ℕ) : 0<layerFactor c j := Real.exp_pos _

theorem layer_budget_le_factor {L' : ℝ} (hl : 0≤L') (j : ℕ) :
    layerBudget L' j≤layerFactor (L'+6) j := by
  apply le_trans _ (layer_budget_six hl j)
  have q := layer_budget_step hl j
  have p : 0≤((layerPred j:ℝ)+1)*L'*layerBudget L' j :=
    mul_nonneg (by positivity) (layer_budget_pos _ _).le
  linarith only [p,q]

/-- Both original norms, the entire remaining time interval and the
special first-layer bound. The input is the quadratic coefficient of F. -/
def LayerControl (B : Mat) (D c : ℝ) : Prop :=
  ∀ (R : ℕ → ℝ) (w : ℕ → ℝ → ℂ) (K : ComplexSlots J 2) (j : ℕ) (r : ℝ),
    0<j → 0<r → layerWindows R w r j → (∑ i ∈ range j,R i)≤D →
    layerSize (layerY B R w K j)+layerSize (nextLayerX B R w K j)≤
      layerFactor c j*(laterProduct R j*(timeSize (R 0) (w 0)*layerSize K)) ∧
    ∀ h ∈ Icc (0:ℝ) (D-∑ i ∈ range j,R i),
      pairAtTime B h (layerY B R w K j)≤
        layerFactor c j*(laterProduct R j*
          ((if j=1 then markIntegral (R 0) (w 0)
            else max (markIntegral (R 0) (w 0)) (timeSize (R 0) (w 0)/Real.sqrt r))*layerSize K))

theorem physical_layer_control (hc : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) D,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6))) :
    LayerControl U D (L+6) := by
  intro R w K j r hj hr windows win
  obtain ⟨hl,_,_,_,hsq⟩ := layer_rate_bounds (ν:=ν) hg hc
  obtain ⟨x,y⟩ := all_layer_budget hν hg he hs hc decay hr K j hj windows win
  have p := later_product_nonneg R j
  have s := layer_size_nonneg K
  have a := mark_integral_nonneg (R 0) (w 0)
  have d : 0≤timeSize (R 0) (w 0) := Real.sqrt_nonneg _
  constructor
  · have q := direct_raise_size hν hg he hs (layerY U R w K j)
    have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
      (show 0≤(layerPred j:ℝ)+1 by positivity)) (layer_size_nonneg (layerY U R w K j))
    unfold nextLayerX
    apply (add_le_add le_rfl (q.trans v)).trans
    rw [←one_add_mul]
    apply (mul_le_mul_of_nonneg_left x (by positivity)).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((layer_budget_step hl j).trans (layer_budget_six hl j))
      (by positivity)
  · intro h hh
    by_cases eq : j=1
    · subst j
      obtain ⟨pr,hw,_⟩ := windows 0 (by decide)
      simp only [sum_range_one] at hh win
      rw [if_pos rfl,later_product_one,one_mul]
      exact ((first_layer_budget hν hg he hs hc decay pr win hw K).2 h hh).trans
        (mul_le_mul_of_nonneg_right (layer_budget_le_factor hl 1) (mul_nonneg a s))
    · rw [if_neg eq]
      have z : 0≤max (markIntegral (R 0) (w 0)) (timeSize (R 0) (w 0)/Real.sqrt r) :=
        le_max_of_le_left a
      exact (y h hh).trans (mul_le_mul_of_nonneg_right (layer_budget_le_factor hl j) (by positivity))

/-- Choose the coupling threshold and exponent before both slab sizes,
all layer counts, all duration sequences and all complex quadratic inputs. -/
theorem uniform_layer_control {ν B A : ℝ} (hν : 0<ν) (hb : 0≤B) (ha : 0≤A) :
    ∃ E c : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<c ∧
    ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤A*M →
    ∀ (ε : ℝ) (he : 0≤ε),ε≤E → ∀ hs : 3*ε<ν^4,
      LayerControl (hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) he hs) (B*n) c := by
  obtain ⟨E,C,ep,es,hc,decay⟩ := slab_position_decay hν hb ha
  have hg : (0:ℝ)≤1 := by norm_num
  have hl := (layer_rate_bounds (ν:=ν) hg hc).1
  refine ⟨E,layerRate ν 1 C+6,ep,es,by linarith,?_⟩
  intro n M inst aspect ε he small hs
  exact physical_layer_control hν hg he hs hc
    (fun t ht => decay n M aspect ε he small hs t ht.1 ht.2)

end
end SlabHeat3D
