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

/-- R21 (183). The initial L² weight may be unbounded. Subsequent
windows need only decrease among themselves. The first bound keeps A. -/
theorem unequal_windows {B : Mat} {c : ℝ} (control : LayerControl B D c)
    (K : ComplexSlots J 2) {j : ℕ} (hj : 0<j)
    (first : 0<R 0)
    (mem : ∀ i<j,MemLp (w i) 2 (volume.restrict (Icc (0:ℝ) (R i))))
    (later : ∀ i ∈ Set.Ico 1 j,1≤R i ∧ ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (R i)),‖w i t‖≤1)
    (mono : AntitoneOn R (Set.Ico 1 j)) (win : (∑ i ∈ range j,R i)≤D) :
    layerSize (layerY B R w K j)+layerSize (nextLayerX B R w K j)≤
      layerFactor c j*(laterProduct R j*(D₀*layerSize K)) ∧
    ∀ h ∈ Icc (0:ℝ) (D-∑ i ∈ range j,R i),
      pairAtTime B h (layerY B R w K j)≤
        layerFactor c j*(laterProduct R j*((if j=1 then A₀ else A₀+D₀/Real.sqrt (R (j-1)))*
          layerSize K)) := by
  have last (p : 1<j) : j-1 ∈ Set.Ico 1 j := ⟨by omega,by omega⟩
  have pr : 0<R (j-1) := by
    by_cases one : j=1
    · simpa [one] using first
    exact lt_of_lt_of_le zero_lt_one (later _ (last (by omega))).1
  have windows : layerWindows R w (R (j-1)) j := by
    intro i hi
    by_cases z : i=0
    · subst i; exact ⟨first,mem _ hi,fun h => False.elim (by omega)⟩
    have a : i ∈ Set.Ico 1 j := ⟨by omega,hi⟩
    exact ⟨lt_of_lt_of_le zero_lt_one (later _ a).1,mem _ hi,fun _ =>
      ⟨mono a (last (by omega)) (by omega),(later _ a).2⟩⟩
  obtain ⟨x,y⟩ := control R w K j _ hj pr windows win
  refine ⟨x,fun h hh => (y h hh).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (layer_factor_pos _ _).le
  apply mul_le_mul_of_nonneg_left _ (later_product_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (layer_size_nonneg K)
  split
  · exact le_rfl
  · exact max_le (le_add_of_nonneg_right (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      (le_add_of_nonneg_left (mark_integral_nonneg _ _))

end
end SlabHeat3D
