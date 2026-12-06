import SlabHeat3D.RayTimeLeg
import SlabHeat3D.RayTransport
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν : ℝ}
local notation "μ" => cellLaw.prod waveLaw

local notation "G" => BoundedContinuousFunction PacketPoint ℂ
local notation "E" => BoundedContinuousFunction.toLp 2 (cellLaw.prod waveLaw) ℂ

private theorem bounded_ray_ae (p : 0<ν) (s : Bool) (t : ℝ) (g : G) :
    ⇑(rayTransport p s t ((E) g)) =ᵐ[μ]
      fun x => (rayEnergy ν s (max t 0) x:ℂ)*g (slabRay ν s (max t 0) x) := by
  filter_upwards [weighted_ray_class_ae p s t ((E) g),
    (slab_ray_law p (le_max_right t 0) s).quasiMeasurePreserving.ae
      (BoundedContinuousFunction.coeFn_toLp 2 (cellLaw.prod waveLaw) ℂ g)] with x e v
  exact e.trans (congrArg ((rayEnergy ν s (max t 0) x:ℂ)* ·) v)

private theorem bounded_ray_bound (p : 0<ν) (s : Bool) (t : ℝ) (g : G) :
    ∀ᵐ x ∂μ,‖rayTransport p s t ((E) g) x‖≤‖g‖ := by
  filter_upwards [bounded_ray_ae p s t g,frequency_regular] with x e h
  have b := (slab_ray_bounds p (le_max_right t 0) s h).2
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg b.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) b.2).trans (g.norm_coe_le_norm _)

theorem bounded_ray_cont (p : 0<ν) (s : Bool) (g : G) :
    Continuous (fun t => rayTransport p s t ((E) g)) := by
  let Y := fun t => rayTransport p s t ((E) g)
  apply continuous_iff_seqContinuous.mpr
  intro u a t
  let F := fun n => Y (u n)-Y a
  have b (n) : ∀ᵐ x ∂μ,‖‖F n x‖^2‖≤(‖g‖+‖g‖)^2 := by
    filter_upwards [Lp.coeFn_sub (Y (u n)) (Y a),bounded_ray_bound p s (u n) g,
      bounded_ray_bound p s a g] with x e h k
    unfold F
    rw [e,Pi.sub_apply,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h k)) 2
  have v : ∀ᵐ x ∂μ,Tendsto (fun n => ‖F n x‖^2) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [ray_time_ae p s a g,bounded_ray_ae p s a g,
      ae_all_iff.mpr (fun n => bounded_ray_ae p s (u n) g),
      ae_all_iff.mpr (fun n => Lp.coeFn_sub (Y (u n)) (Y a))] with x c h e d
    have l : Tendsto (fun n => Y (u n) x) atTop (𝓝 (Y a x)) := by
      unfold Y
      simp_rw [e,h]
      exact c.tendsto.comp t
    unfold F
    simp_rw [d,Pi.sub_apply]
    simpa using ((l.sub_const (Y a x)).norm.pow 2)
  have w := tendsto_integral_of_dominated_convergence (fun _ => (‖g‖+‖g‖)^2)
    (fun n => ((Lp.aestronglyMeasurable (F n)).norm.pow 2)) (integrable_const _) b v
  have e (n) := ray_section_square (F n) (Filter.EventuallyEq.refl _ _)
  change Tendsto (fun n => ∫ x,‖F n x‖^2 ∂μ) atTop (𝓝 (∫ _ : PacketPoint,(0:ℝ) ∂μ)) at w
  simp only [←e,integral_zero] at w
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using w.sqrt

end
end SlabHeat3D
