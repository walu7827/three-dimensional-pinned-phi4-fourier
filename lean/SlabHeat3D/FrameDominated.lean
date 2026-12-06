import SlabHeat3D.FrameMassIntegral
import SlabHeat3D.MovingFrameGrid
import SlabHeat3D.FrameGrazing
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

/-- R6 after (51). Eventual normalization and a fixed-polynomial
majorant suffice. The limiting density is integrable by the same bound. -/
theorem frame_hs_limit (u : ∀ n,Fin (n+1) → ℂ)
    (A : ∀ n,SlabCoord (Site n (m n)) → SlabCoord (Site n (m n)) → ℂ)
    (hu : ∀ᶠ n in atTop,cMass (u n)=1) {C : ℝ}
    (hb : ∀ᶠ n in atTop,∀ q,frameMass (u n) (A n) q≤C)
    {f : FrameSpace → ℝ}
    (h : ∀ᵐ q ∂frameLaw,Tendsto (fun n => frameMass (u n) (A n) q) atTop (𝓝 (f q))) :
    Integrable f frameLaw ∧
      Tendsto (fun n => normalizedHSSq (A n)) atTop (𝓝 (∫ q,f q ∂frameLaw)) := by
  have i (n : ℕ) := (frame_mass_integrable (u n) (A n)).aestronglyMeasurable
  have b : ∀ᶠ n in atTop,∀ q,‖frameMass (u n) (A n) q‖≤C := by
    filter_upwards [hb] with n hn
    intro q
    have p : 0≤frameMass (u n) (A n) q := sum_nonneg (fun _ _ => c_mass_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg p]
    exact hn q
  constructor
  · apply (integrable_const C).mono' (aestronglyMeasurable_of_tendsto_ae _ i h)
    filter_upwards [h] with q l
    exact le_of_tendsto l.norm (b.mono fun _ t => t q)
  · have t := tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall i) (b.mono fun _ t => ae_of_all _ t) (integrable_const C) h
    apply t.congr'
    filter_upwards [hu] with n hn
    exact frame_mass_integral hn _

end
end SlabHeat3D
