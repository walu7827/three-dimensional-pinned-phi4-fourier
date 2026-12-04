import SlabHeat3D.GradientCovariance
import SlabHeat3D.ThermalRestart
namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal

/-- One independent real Brownian motion per phase coordinate in R7.
False indexes position, true indexes momentum. -/
abbrev GradientNoise (n M : ℕ) := (Bool × Site n M) → ℝ≥0 → ℝ

def gradientNoiseLaw (n M : ℕ) [NeZero M] : Measure (GradientNoise n M) :=
  Measure.pi (fun _ => gaussianLimit)

local notation "Ω" => GradientNoise n M
local notation "P" => gradientNoiseLaw n M

instance gradient_noise_probability : IsProbabilityMeasure P := by
  unfold gradientNoiseLaw
  infer_instance

def gradientBrownian (i : Bool × I) (w : Ω) (s : ℝ≥0) := brownian s (w i)

omit [NeZero M] in
theorem gradient_brownian_measurable (i : Bool × I) : Measurable (gradientBrownian i) :=
  measurable_pi_lambda _ fun s => (measurable_brownian s).comp (measurable_pi_apply i)

theorem gradient_brownian_law (i : Bool × I) : HasLaw (gradientBrownian i) gaussianLimit P :=
  hasLaw_brownian.comp ((measurePreserving_eval (fun _ => gaussianLimit) i).hasLaw)

theorem gradient_brownian_independent : iIndepFun gradientBrownian P :=
  iIndepFun_pi (fun _ => hasLaw_brownian.aemeasurable)

theorem gradient_is_brownian (i : Bool × I) :
    IsBrownian (fun s w => gradientBrownian i w s) P where
  toIsPreBrownian := (gradient_brownian_law i).isPreBrownian
  cont := ae_of_all _ (fun w => continuous_brownian (w i))

/-- The factor √2 gives the full Laplacian in the auxiliary generator. -/
def gradientDrive (w : Ω) (s : ℝ) : Ph :=
  ((fun i => Real.sqrt 2*gradientBrownian (false,i) w s.toNNReal),
   fun i => Real.sqrt 2*gradientBrownian (true,i) w s.toNNReal)

omit [NeZero M] in
theorem gradient_drive_continuous (w : Ω) : Continuous (gradientDrive w) :=
  (continuous_pi fun i => continuous_const.mul
    ((continuous_brownian (w (false,i))).comp continuous_real_toNNReal)).prodMk
  (continuous_pi fun i => continuous_const.mul
    ((continuous_brownian (w (true,i))).comp continuous_real_toNNReal))

def gradientNoiseRecord (T : ℝ≥0) (w : Ω) : ThermalRecord n M T :=
  ⟨fun t => gradientDrive w t,(gradient_drive_continuous w).comp continuous_subtype_val⟩

theorem gradient_noise_record_at (T : ℝ≥0) (w : Ω) {s : ℝ} (hs : s ∈ W T) :
    extendRecord (gradientNoiseRecord T w) s=gradientDrive w s :=
  extend_record_at _ ⟨s,hs⟩

theorem gradient_noise_measurable (T : ℝ≥0) :
    Measurable (gradientNoiseRecord (n:=n) (M:=M) T) := by
  apply (ProbabilityTheory.ContinuousMap.measurable_iff_eval _).mpr
  intro s
  exact (measurable_pi_lambda _ fun i => measurable_const.mul
    ((measurable_brownian _).comp (measurable_pi_apply (false,i)))).prodMk
    (measurable_pi_lambda _ fun i => measurable_const.mul
    ((measurable_brownian _).comp (measurable_pi_apply (true,i))))

end
end SlabHeat3D
