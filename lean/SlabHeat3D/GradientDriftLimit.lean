import SlabHeat3D.GradientInvariance
namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "Ω" => GradientNoise n M
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "b" => gradientDrift ν g ε c h
local notation "Y" => gradientState ν g ε c h
local notation "N" => gradientNoiseRecord (n:=n) (M:=M)

open Asymptotics

def gradientTranslation (x : Ph) (w : Ω) (s : ℝ) := x+(gradientDrive w s-gradientDrive w 0)

local notation "V" => gradientTranslation

theorem measurable_gradient_translation (s : ℝ) :
    Measurable (fun z : Ph × Ω => V z.1 z.2 s) := by
  have m (t : ℝ) : Measurable (fun w : Ω => gradientDrive w t) :=
    (measurable_pi_lambda _ fun i => measurable_const.mul
      ((measurable_pi_apply _).comp (gradient_brownian_measurable (false,i)))).prodMk
    (measurable_pi_lambda _ fun i => measurable_const.mul
      ((measurable_pi_apply _).comp (gradient_brownian_measurable (true,i))))
  exact measurable_fst.add (((m s).sub (m 0)).comp measurable_snd)

include hg he hc hh
theorem smooth_gradient_state (t : ℝ≥0) (w : Ω) :
    ContDiff ℝ ∞ (fun x => Y t x w) := by
  let L : ThermalRecord n M t →L[ℝ] Ph :=
    ContinuousMap.evalCLM ℝ (projIcc 0 (t:ℝ) t.coe_nonneg t)
  exact L.contDiff.comp (smooth_gradient_path hg he c hc hh (N t w))

/-- The two paths share the rough increment. Only their difference is
differentiated at zero, as in the physical first-window drift calculation. -/
theorem gradient_drift_limit (x : Ph) (w : Ω) {F : Ph → ℝ} (hf : ContDiff ℝ ∞ F) :
    Tendsto (fun s : ℝ => (F (Y s.toNNReal x w)-F (V x w s))/s)
      (𝓝[>] 0) (𝓝 (fderiv ℝ F x (b x))) := by
  let X := extendRecord (gradientPath ν g ε c h (N 1 w) x)
  let U := V x w
  let B := fun s => ∫ r in (0:ℝ)..s,b (X r)
  let L := fderiv ℝ F x
  have cb : Continuous (fun r => b (X r)) :=
    (smooth_gradient_drift c).continuous.comp (extend_record_cont _)
  have x0 : X 0=x := by
    simpa [X] using (gradient_record_drive (ν:=ν) hg he c hc hh x w 1).2 0 (by simp)
  have db : HasDerivAt B (b x) 0 := by
    rw [←x0]
    exact intervalIntegral.integral_hasDerivAt_right (cb.intervalIntegrable ..)
      cb.aestronglyMeasurable.stronglyMeasurableAtFilter cb.continuousAt
  have z : B 0=0 := by simp [B]
  have cu : Continuous U := continuous_const.add ((gradient_drive_continuous w).sub continuous_const)
  have u : Tendsto U (𝓝 0) (𝓝 x) := by simpa [U,gradientTranslation] using cu.tendsto 0
  have pair : Tendsto (fun s => (U s+B s,U s)) (𝓝 0) (𝓝 (x,x)) :=
    (by simpa [z] using u.add db.continuousAt.tendsto :
      Tendsto (fun s => U s+B s) (𝓝 0) (𝓝 x)).prodMk_nhds u
  have strict : HasStrictFDerivAt F L x := hf.contDiffAt.hasStrictFDerivAt (by simp)
  have rem : (fun s => F (U s+B s)-F (U s)-L (B s)) =o[𝓝 0] (fun s => s) := by
    have d : B =O[𝓝 0] (fun s => s) := by simpa only [z,sub_zero] using db.isBigO_sub
    apply IsLittleO.trans_isBigO _ d
    simpa only [Function.comp_def,add_sub_cancel_left] using strict.isLittleO.comp_tendsto pair
  have lin := (L.hasFDerivAt.comp_hasDerivAt 0 db).tendsto_slope
  have a := (rem.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds).add lin
  rw [zero_add] at a
  apply (a.mono_left (nhdsWithin_mono _ (fun s (hs : 0<s) => ne_of_gt hs))).congr'
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with s hs
  have st : s ∈ W ((1:ℝ≥0):ℝ) := ⟨hs.1.le,by simpa using hs.2⟩
  have eq : Y s.toNNReal x w=U s+B s := by
    rw [←gradient_horizon_real hg he c hc hh x w st]
    change X s=_
    have p : X s=x+B s+(gradientDrive w s-gradientDrive w 0) :=
      (gradient_record_drive hg he c hc hh x w 1).2 s st
    rw [p]
    unfold U gradientTranslation
    abel
  rw [eq,slope_def_field,Function.comp_apply,Function.comp_apply,z,map_zero]
  change _=(F (U s+B s)-F (U s))/s
  ring

end
end SlabHeat3D
