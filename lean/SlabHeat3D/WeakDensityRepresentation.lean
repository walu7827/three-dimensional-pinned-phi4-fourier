import SlabHeat3D.DensityDualBall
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

theorem density_test_error {f g a : ℝ → ℂ} (cf : Continuous f)
    (mg : MemLp g 2 μ₀) (ca : Continuous a) {K : ℝ}
    (bound : ∀ x ∈ Icc 0 B,‖a x‖≤K) :
    ‖(∫ x,a x*f x ∂μ₀)-(∫ x,a x*g x ∂μ₀)‖≤K*∫ x,‖f x-g x‖ ∂μ₀ := by
  have mf : MemLp f 2 μ₀ := continuous_density_mem cf
  have ma : MemLp a 2 μ₀ := continuous_density_mem ca
  have i : Integrable (fun x => f x-g x) μ₀ := (mf.sub mg).integrable (by norm_num)
  have p : Integrable (fun x => a x*f x) μ₀ := ma.integrable_mul mf
  have q : Integrable (fun x => a x*g x) μ₀ := ma.integrable_mul mg
  rw [←integral_sub p q,←integral_const_mul]
  apply norm_integral_le_of_norm_le (i.norm.const_mul K)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [←mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (bound x hx) (norm_nonneg _)

/-- Any limit on continuous tests is integration against one L²
density. No convergence of the entire sequence is asserted. -/
theorem weak_density_representation {C : ℝ} (cp : 0≤C)
    (f g : ℕ → ℝ → ℂ) {e : ℕ → ℝ} (zero : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ i in atTop,Continuous (f i) ∧ MemLp (g i) 2 μ₀ ∧
      (∫ x,‖g i x‖^2 ∂μ₀)≤C^2 ∧ (∫ x,‖f i x-g i x‖ ∂μ₀)≤e i)
    (limit : (ℝ → ℂ) → ℂ)
    (conv : ∀ a : ℝ → ℂ,Continuous a →
      Tendsto (fun i => ∫ x,a x*f i x ∂μ₀) atTop (𝓝 (limit a))) :
    ∃ j : ℝ → ℂ,MemLp j 2 μ₀ ∧ ∀ a : ℝ → ℂ,Continuous a →
      limit a=∫ x,a x*j x ∂μ₀ := by
  classical
  let good := fun i => MemLp (g i) 2 μ₀ ∧ (∫ x,‖g i x‖^2 ∂μ₀)≤C^2
  have ex (i) : ∃ z : V,good i → ‖z‖≤C ∧ ∀ a : ℝ → ℂ,∀ m : MemLp a 2 μ₀,
      ⟪z,m.toLp a⟫_ℂ=∫ x,a x*g i x ∂μ₀ := by
    by_cases p : good i
    · obtain ⟨z,q⟩ := density_dual_ball p.1 cp p.2
      exact ⟨z,fun _ => q⟩
    · exact ⟨0,fun q => (p q).elim⟩
  choose z hz using ex
  obtain ⟨v,_,hv⟩ := density_ball_cluster z (h.mono fun i p => (hz i ⟨p.2.1,p.2.2.1⟩).1)
  refine ⟨star (fun x => v x),(Lp.memLp v).star,?_⟩
  intro a ca
  have m : MemLp a 2 μ₀ := continuous_density_mem ca
  obtain ⟨K,k⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=B)).exists_bound_of_continuousOn ca.continuousOn
  have t : Tendsto (fun i => (∫ x,a x*f i x ∂μ₀)-⟪z i,m.toLp a⟫_ℂ) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    have q := zero.const_mul (max K 0)
    rw [mul_zero] at q
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [h] with i p
    rw [(hz i ⟨p.2.1,p.2.2.1⟩).2 a m]
    exact (density_test_error p.1 p.2.1 ca (fun x hx => (k x hx).trans (le_max_left K 0))).trans
      (mul_le_mul_of_nonneg_left p.2.2.2 (le_max_right _ _))
  have u := (conv a ca).sub t
  simp only [sub_sub_cancel,sub_zero] at u
  rw [←hv _ _ u,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp] with x hx
  rw [RCLike.inner_apply,hx]
  rfl

end
end SlabHeat3D
