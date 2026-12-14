import SlabHeat3D.GradientGaussianStep
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.BareHeatKernel
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.GradientBarrier
import SlabHeat3D.Bonded.GradientComparison
import SlabHeat3D.Bonded.GradientCorrelation
import SlabHeat3D.Bonded.GradientCoupling
import SlabHeat3D.Bonded.GradientCovariance
import SlabHeat3D.Bonded.GradientCurve
import SlabHeat3D.Bonded.GradientDerivative
import SlabHeat3D.Bonded.GradientDrift
import SlabHeat3D.Bonded.GradientDriftAverage
import SlabHeat3D.Bonded.GradientDriftLimit
import SlabHeat3D.Bonded.GradientEnvelope
import SlabHeat3D.Bonded.GradientEvolution
import SlabHeat3D.Bonded.GradientExistence
import SlabHeat3D.Bonded.GradientInput
import SlabHeat3D.Bonded.GradientInvariance
import SlabHeat3D.Bonded.GradientMixCost
import SlabHeat3D.Bonded.GradientMixing
import SlabHeat3D.Bonded.GradientPair
import SlabHeat3D.Bonded.GradientPairContinuity
import SlabHeat3D.Bonded.GradientPath
import SlabHeat3D.Bonded.GradientPathMoments
import SlabHeat3D.Bonded.GradientRestart
import SlabHeat3D.Bonded.GradientShortBounds
import SlabHeat3D.Bonded.GradientStationary
import SlabHeat3D.Bonded.GradientTimeCost
import SlabHeat3D.Bonded.GradientTransition
import SlabHeat3D.Bonded.GradientWindow
import SlabHeat3D.Bonded.HartreePhysicalDrift
import SlabHeat3D.Bonded.HartreeSlab
import SlabHeat3D.Bonded.IntegratedBareHeat
import SlabHeat3D.Bonded.LatticePolynomial
import SlabHeat3D.Bonded.Nonexplosion
import SlabHeat3D.Bonded.PotentialWork
import SlabHeat3D.Bonded.Preparation
import SlabHeat3D.Bonded.PreparedMoment
import SlabHeat3D.Bonded.QuarticHessian
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.SlabGreenComparison
import SlabHeat3D.Bonded.SlabHeatOrder
import SlabHeat3D.Bonded.SlabParabolic
import SlabHeat3D.Bonded.SlabStiffnessRows
import SlabHeat3D.Bonded.StaticInterpolation
import SlabHeat3D.Bonded.StaticNormalization
import SlabHeat3D.Bonded.StaticParts
import SlabHeat3D.Bonded.StaticScore
import SlabHeat3D.Bonded.SupportPairs
import SlabHeat3D.Bonded.Trajectory
namespace SlabHeat3D.Bonded
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
variable [BondWeights n]
local notation "I" => Site n M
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
local notation "ρ" => staticLaw ν g ε c h
local notation "Y" => gradientState ν g ε c h
local notation "V" => gradientTranslation

/-- The elementary heat step for the full Laplacian. Its integration
variables have a single law for all step sizes, including zero. -/
def gaussianCorrelation (ν g ε : ℝ) (c : Conf) (h : ℝ) (f l : Ph → ℝ)
    (t : ℝ≥0) (s : ℝ) :=
  ∫ z,f (gradientState ν g ε c h t
    (z.1.1+Real.sqrt (2*s) • gradientVectorPhase z.1.2) z.2)*l z.1.1
      ∂(((staticLaw ν g ε c h).prod (gradientNormals n M)).prod P)

include hν hg he hc hh
theorem translated_eq_gaussian {f l : Ph → ℝ} (hf : TG f) (hl : TG l)
    (t : ℝ≥0) {s : ℝ} (hs : 0≤s) :
    translatedCorrelation ν g ε c h f l t s=gaussianCorrelation ν g ε c h f l t s := by
  letI := static_probability hν hg he c hc hh
  let F := fun z : (Ph × GradientVector n M) × Ω =>
    f (Y t (z.1.1+Real.sqrt 2 • gradientVectorPhase z.1.2) z.2)*l z.1.1
  have m : Measurable F := (hf.1.continuous.measurable.comp
    ((measurable_gradient_state hg he c hc hh t).comp
      (((measurable_fst.comp measurable_fst).add (measurable_const.smul
        (measurable_gradient_vector.comp (measurable_snd.comp measurable_fst)))).prodMk
        measurable_snd))).mul (hl.1.continuous.measurable.comp (measurable_fst.comp measurable_fst))
  have a := ((MeasurePreserving.id ρ).prod
    (gradient_increment_law (n:=n) (M:=M) s.toNNReal)).prod (MeasurePreserving.id P)
  letI : SFinite (gradientNormals n M) :=
    inferInstanceAs (SFinite (Measure.pi fun _ : Bool × I => gaussianReal 0 1))
  have scale := gradient_scaled_law (n:=n) (M:=M) s.toNNReal
  have ds := (MeasurePreserving.id ρ).prod scale
  have d := ds.prod (MeasurePreserving.id P)
  refine Eq.trans ?_ ((a.hasLaw.integral_comp m.aestronglyMeasurable).trans
    ((d.hasLaw.integral_comp m.aestronglyMeasurable).symm.trans ?_))
  · apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    have eq : V z.1.1 z.1.2 s=z.1.1+Real.sqrt 2 •
        gradientVectorPhase (fun i => gradientFuture 0 z.1.2 i s.toNNReal) := by
      unfold gradientTranslation
      congr 1
      have inc (i : Bool × I) : gradientFuture 0 z.1.2 i s.toNNReal=
          gradientBrownian i z.1.2 s.toNNReal-gradientBrownian i z.1.2 0 := by
        change gradientBrownian i z.1.2 (0+s.toNNReal)-_=_
        rw [zero_add]
        rfl
      ext i <;> simp [gradientDrive,gradientVectorPhase,inc,mul_sub]
    change f (Y t (V z.1.1 z.1.2 s) z.2)*_=_
    rw [eq]
    rfl
  · apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    have eq : Real.sqrt 2 • gradientVectorPhase (fun i => Real.sqrt (s.toNNReal:ℝ)*z.1.2 i)=
        Real.sqrt (2*s) • gradientVectorPhase z.1.2 := by
      rw [Real.coe_toNNReal _ hs,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),SemigroupAction.mul_smul]
      rfl
    change f (Y t (z.1.1+Real.sqrt 2 • gradientVectorPhase
      (fun i => Real.sqrt (s.toNNReal:ℝ)*z.1.2 i)) z.2)*l z.1.1=_
    rw [eq]

end
end SlabHeat3D.Bonded
