import SlabHeat3D.LayerInductionStep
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

theorem first_layer_budget (hc : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) D,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (hr : 0<R 0) (win : R 0≤D)
    (hw : MemLp (w 0) 2 (volume.restrict (Icc (0:ℝ) (R 0)))) (K : ComplexSlots J 2) :
    layerSize (layerY U R w K 1)≤layerBudget L 1*(D₀*layerSize K) ∧
    ∀ h ∈ Icc (0:ℝ) (D-R 0),pairAtTime U h (layerY U R w K 1)≤
      layerBudget L 1*(A₀*layerSize K) := by
  obtain ⟨hl,hf,_,ht,_⟩ := layer_rate_bounds (ν:=ν) hg hc
  have b : 2*L≤layerBudget L 1 := by
    have q := layer_budget_mul hl 0
    norm_num [layerPred,layerBudget] at q ⊢
    exact q
  have s := layer_size_nonneg K
  have d : 0≤D₀ := Real.sqrt_nonneg _
  have a := mark_integral_nonneg (R 0) (w 0)
  constructor
  · have q := raised_layer_size (k:=1) hν hg he hs hr hc.le
      (fun t h => decay t ⟨h.1,h.2.trans win⟩) hw K
    rw [show ((1:ℕ):ℝ)+1=2 by norm_num] at q
    apply q.trans
    rw [←mul_assoc,←mul_assoc,mul_assoc (2*threeCost ν C)]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤2)).trans b)
      (mul_nonneg d s)
  · intro h hh
    apply (raised_first_pair hν hg he hs hh.1 hh.2 hc decay hw K).trans
    rw [←mul_assoc,←mul_assoc,mul_assoc (2*freshCost ν g C)]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ)≤2)).trans b)
      (mul_nonneg a s)

end
end SlabHeat3D
