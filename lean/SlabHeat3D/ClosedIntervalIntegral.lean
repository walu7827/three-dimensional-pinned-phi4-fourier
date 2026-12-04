import SlabHeat3D.GibbsGreen

namespace SlabHeat3D
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}

open MeasureTheory Filter Set
open scoped Topology

/-- R7 (58) only integrates derivatives along the closed interpolation
interval. At the harmonic endpoint the quartic tilt need not exist to
the left of zero. -/
theorem closed_interval_integral_deriv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F D : ℝ → Ω → ℝ) (b : Ω → ℝ)
    (hi : ∀ t ∈ Set.Icc (0:ℝ) 1,Integrable (F t) μ)
    (hb : Integrable b μ)
    (hd : ∀ x t,t ∈ Set.Icc (0:ℝ) 1 →
      HasDerivWithinAt (fun r => F r x) (D t x) (Set.Icc 0 1) t)
    (bound : ∀ x t,t ∈ Set.Icc (0:ℝ) 1 → ‖D t x‖≤b x)
    {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun t => ∫ x,F t x ∂μ) (∫ x,D h x ∂μ) (Set.Icc 0 1) h := by
  let L := 𝓝[Set.Icc 0 1 \ {h}] h
  have u : ∀ᶠ t in L,t ∈ Set.Icc (0:ℝ) 1 ∧ t≠h := self_mem_nhdsWithin
  let S := fun t x => slope (fun r => F r x) h t
  have a : ∀ᶠ t in L,AEStronglyMeasurable (S t) μ := by
    filter_upwards [u] with t ht
    simp only [S,slope_def_field]
    exact (((hi t ht.1).sub (hi h hh)).div_const (t-h)).aestronglyMeasurable
  have v : ∀ᶠ t in L,∀ᵐ x ∂μ,‖S t x‖≤b x := by
    filter_upwards [u] with t ht
    apply ae_of_all
    intro x
    rw [show S t x=(F t x-F h x)/(t-h) from slope_def_field _ _ _,norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ht.2))).mpr
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f':=fun r => D r x)
      (hd x) (bound x) (convex_Icc _ _) hh ht.1
  have w := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (f:=D h) b a v hb
    (ae_of_all _ fun x => hasDerivWithinAt_iff_tendsto_slope.mp (hd x h hh))
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply w.congr'
  filter_upwards [u] with t ht
  simp only [S,slope_def_field]
  rw [integral_div,integral_sub (hi t ht.1) (hi h hh)]

end
end SlabHeat3D
