import SlabHeat3D.LayerConclusion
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

theorem all_window_product (R : ℕ → ℝ) {j : ℕ} (hj : 0<j) :
    (∏ i ∈ range j,Real.sqrt (R i))=laterProduct R j*Real.sqrt (R 0) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases z : j=0
    · subst j; simp [later_product_one]
    have h : 0<j := by omega
    rw [prod_range_succ,ih h,later_product_step R h]
    ring

/-- R20 (177) with r equal to the actual running minimum. Durations
need not be ordered. The fixed input norm is displayed explicitly. -/
theorem minimum_windows {B : Mat} {c : ℝ} (control : LayerControl B D c)
    (K : ComplexSlots J 2) {j : ℕ} (hj : 0<j)
    (dur : ∀ i<j,1≤R i)
    (mem : ∀ i<j,MemLp (w i) 2 (volume.restrict (Icc (0:ℝ) (R i))))
    (unit : ∀ i<j,∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (R i)),‖w i t‖≤1)
    (win : (∑ i ∈ range j,R i)≤D) :
    let m := ∏ i ∈ range j,Real.sqrt (R i)
    let r := ((range j).image R).min' ((nonempty_range_iff.mpr hj.ne').image R)
    layerSize (layerY B R w K j)+layerSize (nextLayerX B R w K j)≤
      layerFactor c j*m*layerSize K ∧
    ∀ h ∈ Icc (0:ℝ) (D-∑ i ∈ range j,R i),
      pairAtTime B h (layerY B R w K j)≤
        13*layerFactor c j*m/Real.sqrt r*layerSize K := by
  intro m r
  have lower (i : ℕ) (hi : i<j) : r≤R i :=
    min'_le _ _ (mem_image_of_mem R (mem_range.mpr hi))
  have hr : 0<r := by
    have a : r ∈ (range j).image R := min'_mem _ _
    obtain ⟨i,hi,eq⟩ := mem_image.mp a
    rw [←eq]
    exact zero_lt_one.trans_le (dur i (mem_range.mp hi))
  have windows : layerWindows R w r j :=
    fun i hi => ⟨zero_lt_one.trans_le (dur i hi),mem i hi,fun _ => ⟨lower i hi,unit i hi⟩⟩
  obtain ⟨x,y⟩ := control R w K j r hj hr windows win
  have p := (layer_factor_pos c j).le
  have q := later_product_nonneg R j
  have s := layer_size_nonneg K
  have a := (windows 0 hj).1
  have d := time_size_le a (mem 0 hj) (unit 0 hj)
  have b := mark_integral_le a.le (mem 0 hj) (unit 0 hj)
  have z := Real.sqrt_pos.mpr hr
  have l := Real.sqrt_le_sqrt (lower 0 hj)
  have f : (if j=1 then A₀ else max A₀ (D₀/Real.sqrt r))≤13*Real.sqrt (R 0)/Real.sqrt r := by
    have g : (13:ℝ)≤13*Real.sqrt (R 0)/Real.sqrt r := (le_div_iff₀ z).mpr (by linarith)
    split
    · exact b.trans g
    · exact max_le (b.trans g) (div_le_div_of_nonneg_right (by linarith) z.le)
  unfold m
  rw [all_window_product R hj]
  constructor
  · apply x.trans
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right d s) q) p).trans_eq (by ring)
  · intro h hh
    apply (y h hh).trans
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right f s) q) p).trans_eq (by ring)

end
end SlabHeat3D
