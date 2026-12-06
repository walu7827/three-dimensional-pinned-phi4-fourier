import SlabHeat3D.MacroDensityConclusion
import Mathlib.Analysis.Normed.Module.WeakDual
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
open scoped InnerProductSpace
variable {B : ℝ}
local notation "μ₀" => volume.restrict (Icc (0:ℝ) B)
local notation "V" => Lp ℂ 2 μ₀

/-- Identify complex bilinear testing by g with the Hilbert functional
of its conjugate. This is the L² ball used immediately after (188). -/
theorem density_dual_ball {g : ℝ → ℂ} (m : MemLp g 2 μ₀) {C : ℝ}
    (cp : 0≤C) (bound : (∫ x,‖g x‖^2 ∂μ₀)≤C^2) :
    ∃ z : V,‖z‖≤C ∧ ∀ f : ℝ → ℂ,∀ h : MemLp f 2 μ₀,
      ⟪z,h.toLp f⟫_ℂ=∫ x,f x*g x ∂μ₀ := by
  let z := m.star.toLp (star g)
  refine ⟨z,?_,?_⟩
  · have e : ‖z‖^2=∫ x,‖g x‖^2 ∂μ₀ := by
      apply Complex.ofReal_injective
      have q : ⟪z,z⟫_ℂ=(‖z‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
      rw [Complex.ofReal_pow,←q,L2.inner_def,
        ←integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [m.star.coeFn_toLp] with x hx
      change ⟪z x,z x⟫_ℂ=_
      change z x=star (g x) at hx
      rw [hx,Complex.ofReal_pow,←norm_star (g x)]
      exact inner_self_eq_norm_sq_to_K _
    exact le_of_sq_le_sq (e.trans_le bound) cp
  · intro f h
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [m.star.coeFn_toLp,h.coeFn_toLp] with x hx hy
    change z x=star (g x) at hx
    rw [RCLike.inner_apply,hx,hy]
    simp

/-- Weak compactness in the form needed for measure limits. Evaluation
at any test with a limit identifies that limit at the same cluster point. -/
theorem density_ball_cluster {C : ℝ} (z : ℕ → V) (h : ∀ᶠ i in atTop,‖z i‖≤C) :
    ∃ v : V,‖v‖≤C ∧ ∀ a : V,∀ b : ℂ,
      Tendsto (fun i => ⟪z i,a⟫_ℂ) atTop (𝓝 b) → ⟪v,a⟫_ℂ=b := by
  let D := InnerProductSpace.toDual ℂ V
  let f := fun i => StrongDual.toWeakDual (D (z i))
  obtain ⟨q,hq,k⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℂ V) C).exists_mapClusterPt
    (u:=f) (f:=atTop) (le_principal_iff.mpr (by
      change ∀ᶠ i in atTop,D (z i) ∈ Metric.closedBall (0 : StrongDual ℂ V) C
      simpa only [Metric.mem_closedBall,dist_zero_right,D,LinearIsometryEquiv.norm_map] using h))
  obtain ⟨v,e⟩ := D.surjective (WeakDual.toStrongDual q)
  refine ⟨v,?_,?_⟩
  · change WeakDual.toStrongDual q ∈ Metric.closedBall (0 : StrongDual ℂ V) C at hq
    rw [←e,Metric.mem_closedBall,dist_zero_right,D.norm_map] at hq
    exact hq
  · intro a b t
    have p := k.continuousAt_comp (WeakDual.eval_continuous a).continuousAt
    have l : NeBot (𝓝 (q a) ⊓ Filter.map (fun i => ⟪z i,a⟫_ℂ) atTop) := p
    have eq : q a=b := eq_of_nhds_neBot (l.mono (inf_le_inf le_rfl t))
    change D v a=b
    rw [e]
    exact eq

end
end SlabHeat3D
