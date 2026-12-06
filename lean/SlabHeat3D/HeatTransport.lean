import SlabHeat3D.PhaseNormals
import SlabHeat3D.HeatStaticParts
import SlabHeat3D.HeatDomination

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
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "Y" => gradientState ν g ε c h
local notation "N" => gradientNoiseRecord (n:=n) (M:=M)
local notation "V" => GradientVector n M
local notation "v" => gradientVectorPhase
local notation "T3" => (Ph × V) × Ω

def heatPoint (r : ℝ) (z : T3) := z.1.1+r • v z.1.2

def heatTransport (ν g ε : ℝ) (c : Conf) (h : ℝ) (f : Ph → ℝ) (t : ℝ≥0) (w : Ω) :=
  fun x => f (gradientState ν g ε c h t x w)

def heatValue (ν g ε : ℝ) (c : Conf) (h : ℝ) (f : Ph → ℝ) (t : ℝ≥0) (r : ℝ) (z : T3) :=
  heatTransport ν g ε c h f t z.2 (heatPoint r z)

def heatSlope (ν g ε : ℝ) (c : Conf) (h : ℝ) (f : Ph → ℝ) (t : ℝ≥0) (r : ℝ) (z : T3) :=
  fderiv ℝ (heatTransport ν g ε c h f t z.2) (heatPoint r z) (v z.1.2)

local notation "F" => heatTransport ν g ε c h
local notation "U" => heatValue ν g ε c h
local notation "L" => heatSlope ν g ε c h

theorem measurable_heat_point (r : ℝ) : Measurable (heatPoint (n:=n) (M:=M) r) :=
  (measurable_fst.comp measurable_fst).add
    (measurable_const.smul (measurable_gradient_vector.comp (measurable_snd.comp measurable_fst)))

include hg he hc hh

theorem smooth_heat_transport {f : Ph → ℝ} (hf : TG f) (t : ℝ≥0) (w : Ω) :
    ContDiff ℝ ∞ (F f t w) :=
  hf.1.comp (smooth_gradient_state hg he c hc hh t w)

theorem heat_value_deriv {f : Ph → ℝ} (hf : TG f) (t : ℝ≥0) (z : T3) (r : ℝ) :
    HasDerivAt (fun s => U f t s z) (L f t r z) r := by
  have a : HasDerivAt (fun s => heatPoint s z) (v z.1.2) r := by
    simpa only [one_smul] using
      (((hasDerivAt_id' r).smul_const (v z.1.2)).const_add z.1.1)
  exact (((smooth_heat_transport hg he c hc hh hf t z.2).differentiable
    (by simp) (heatPoint r z)).hasFDerivAt.comp_hasDerivAt r a)

set_option maxHeartbeats 600000 in
theorem measurable_heat_value {f : Ph → ℝ} (hf : TG f) (t : ℝ≥0) (r : ℝ) :
    Measurable (U f t r) :=
  by
    have m : Measurable (fun z : T3 => (heatPoint r z,z.2)) :=
      (measurable_heat_point r).prodMk measurable_snd
    exact hf.1.continuous.measurable.comp
      ((measurable_gradient_state (ν:=ν) hg he c hc hh t).comp m)

set_option maxHeartbeats 600000 in
theorem measurable_heat_slope {f : Ph → ℝ} (hf : TG f) (t : ℝ≥0) (r : ℝ) :
    Measurable (L f t r) := by
  have m := measurable_heat_value (ν:=ν) hg he c hc hh hf t
  apply measurable_of_tendsto_metrizable' (𝓝[≠] r)
    (f:=fun s z => (U f t s z-U f t r z)/(s-r))
    (fun s => ((m s).sub (m r)).div_const _)
  apply tendsto_pi_nhds.mpr
  intro z
  apply (heat_value_deriv hg he c hc hh hf t z r).tendsto_slope.congr
  intro s
  rw [slope_def_field]

include hν in
theorem heat_transport_norm {f : Ph → ℝ} (hf : TG f) (t : ℝ≥0) (w : Ω) (x a : Ph) :
    |fderiv ℝ (F f t w) x a|≤‖fderiv ℝ f (Y t x w)‖*(gradientMixRate ν t*‖a‖) := by
  let B := fun y => Y t y w
  have p : 0≤gradientMixRate ν t := by unfold gradientMixRate; positivity
  have lip : LipschitzWith ⟨_,p⟩ B := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro y z
    rw [dist_eq_norm,dist_eq_norm]
    exact gradient_endpoint_contraction hν hg he c hc hh (N t w) y z ⟨t.coe_nonneg,le_rfl⟩
  change |fderiv ℝ (f ∘ B) x a|≤_
  rw [fderiv_comp x (hf.1.differentiable (by simp) _)
    ((smooth_gradient_state hg he c hc hh t w).differentiable (by simp) x),
    ContinuousLinearMap.comp_apply,←Real.norm_eq_abs]
  apply ((fderiv ℝ f (B x)).le_opNorm _).trans
  exact mul_le_mul_of_nonneg_left (((fderiv ℝ B x).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ lip) (norm_nonneg _))) (norm_nonneg _)

end
end SlabHeat3D
