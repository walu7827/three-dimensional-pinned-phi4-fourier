import SlabHeat3D.CrossingQuadratic
import SlabHeat3D.CubeRows
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
open Set
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

/-- The time cost for one real coordinate of the remaining legs. -/
theorem stationary_three_bound (hR : 0<R) {C : ℝ} (hc : 0≤C)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {b : Site n M → ℝ → ℝ} (hb : ∀ i,MemLp (b i) 2 μ) :
    (∑ x,(∫ s,weightedFeature b (initialThree U) x s ∂μ)^2)≤
      12*(C*(1/ν^2)^2)*(∫ s,∑ i,b i s^2 ∂μ) := by
  apply (stationary_three_integral hν hg he hs hR hb).trans
  apply crossing_schur (integrable_finset_sum _ (fun i _ => (hb i).integrable_sq))
    (fun t => sum_nonneg fun _ _ => sq_nonneg _)
    (lag_product_integrable hb (stationary_cube_cont U)) (by positivity)
  intro s hs' t ht
  have w : |s-t| ∈ Icc (0:ℝ) R :=
    ⟨abs_nonneg _,abs_sub_le_iff.mpr ⟨by linarith [hs'.2,ht.1],by linarith [ht.2,hs'.1]⟩⟩
  have a := cube_row_bound (fun i => b i s) (fun i => b i t) (lagCov U (s-t))
    (show 0≤C*crossingWeight (s,t) by unfold crossingWeight; positivity)
    (fun i j => (lag_entry_bound U (s-t) i j).trans (decay _ w))
    (fun i => (lag_square_rows hν hg he hs (s-t) i).1)
    (fun i => (lag_square_rows hν hg he hs (s-t) i).2)
  exact a.trans_eq (by ring)
end
end SlabHeat3D
