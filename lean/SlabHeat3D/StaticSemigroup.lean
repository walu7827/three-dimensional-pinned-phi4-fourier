import SlabHeat3D.StaticGradientBound

namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "Conf" => Field n M
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "Ω" => GradientNoise n M
local notation "P" => gradientNoiseLaw n M
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "E" => gradientEndpoint ν g ε c h
local notation "N" => gradientNoiseRecord (n:=n) (M:=M)
local notation "F" => heatTransport ν g ε c h
local notation "L" => heatSlope ν g ε c h

def staticSemigroup (ν g ε : ℝ) (c : Conf) (h : ℝ) (t : ℝ≥0) (f : Ph → ℝ) (x : Ph) :=
  ∫ w,heatTransport ν g ε c h f t w x ∂P

include hg he hc hh
theorem measurable_transport_derivative {f : Ph → ℝ} (hf : TG f) (t : ℝ≥0) (x : Ph) :
    Measurable (fun w => fderiv ℝ (F f t w) x) := by
  let B := ThermalRecord n M t
  let G := fun z : Ph × B => f (E z.2 t z.1)
  let A : B →L[ℝ] Ph := ContinuousMap.evalCLM ℝ (projIcc 0 (t:ℝ) t.coe_nonneg t)
  have d : ContDiff ℝ ∞ G := hf.1.comp (A.contDiff.comp
    (smooth_joint_gradient hg he c hc hh))
  let j := (ContinuousLinearMap.id ℝ Ph).prod (0 : Ph →L[ℝ] B)
  have a : Continuous (fun w : B => (fderiv ℝ G (x,w)).comp j) :=
    ((d.fderiv_right (m:=∞) (by simp)).continuous.comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have e (w : Ω) : fderiv ℝ (F f t w) x=(fderiv ℝ G (x,N t w)).comp j := by
    exact (((d.differentiable (by simp)) (x,N t w)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const (N t w) x))).fderiv
  simp_rw [e]
  exact a.measurable.comp (gradient_noise_measurable t)

include hν
/-- Derivative of T_t f at each initial point. Domination on a whole
ball justifies averaging the spatial derivative of the actual flow. -/
theorem static_semigroup_derivative {f : Ph → ℝ} (hf : TG f) (t : ℝ≥0) (x : Ph) :
    Integrable (fun w => fderiv ℝ (F f t w) x) P ∧
    HasFDerivAt (staticSemigroup ν g ε c h t f) (∫ w,fderiv ℝ (F f t w) x ∂P) x := by
  have p : 0≤gradientMixRate ν t := by unfold gradientMixRate; positivity
  obtain ⟨G,a,d⟩ := gradient_window_moments (ν:=ν) hg he c hc hh
    (moment_constant (show 0≤‖x‖+1 by positivity)) (MeasurePreserving.id P) t
  obtain ⟨B,k,e⟩ := moment_test_bound a hf
  have m (y : Ph) : Measurable (fun w => F f t w y) :=
    hf.1.continuous.measurable.comp ((measurable_gradient_state hg he c hc hh t).comp
      (measurable_const.prodMk measurable_id))
  have i : Integrable (fun w => F f t w x) P := by
    apply (moment_integrable k).mono' (m x).aestronglyMeasurable
    exact ae_of_all _ fun w => (Real.norm_eq_abs _).le.trans
      (e w _ (d w x (by linarith) t ⟨t.coe_nonneg,le_rfl⟩)).1
  have j := (moment_integrable k).mul_const (gradientMixRate ν t)
  have u (w : Ω) (y : Ph) (hy : y ∈ Metric.ball x 1) :
      ‖fderiv ℝ (F f t w) y‖≤B w*gradientMixRate ν t := by
    have q : ‖y‖≤‖x‖+1 := by
      have r := norm_sub_norm_le y x
      rw [Metric.mem_ball,dist_eq_norm] at hy
      linarith
    have z := (e w _ (d w y q t ⟨t.coe_nonneg,le_rfl⟩)).2
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (k.pos w) p) (fun v₀ => ?_)
    rw [Real.norm_eq_abs,mul_assoc]
    exact (heat_transport_norm hν hg he c hc hh hf t w y v₀).trans
      (mul_le_mul_of_nonneg_right z (mul_nonneg p (norm_nonneg _)))
  have md := (measurable_transport_derivative (ν:=ν) hg he c hc hh hf t x).aestronglyMeasurable
    (μ:=P)
  refine ⟨j.mono' md (ae_of_all _ fun w => u w x (Metric.mem_ball_self zero_lt_one)),?_⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    («F»:=fun y w => F f t w y) (F':=fun y w => fderiv ℝ (F f t w) y)
    (Metric.ball_mem_nhds x zero_lt_one) (Eventually.of_forall fun y => (m y).aestronglyMeasurable)
    i md (ae_of_all _ u) j (ae_of_all _ fun w y _ =>
      ((smooth_heat_transport hg he c hc hh hf t w).differentiable (by simp) y).hasFDerivAt)

end
end SlabHeat3D
