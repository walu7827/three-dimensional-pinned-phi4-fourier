import SlabHeat3D.GradientCorrelation
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.BareHeatKernel
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.GradientBarrier
import SlabHeat3D.Bonded.GradientComparison
import SlabHeat3D.Bonded.GradientCoupling
import SlabHeat3D.Bonded.GradientCovariance
import SlabHeat3D.Bonded.GradientCurve
import SlabHeat3D.Bonded.GradientDrift
import SlabHeat3D.Bonded.GradientEnvelope
import SlabHeat3D.Bonded.GradientEvolution
import SlabHeat3D.Bonded.GradientExistence
import SlabHeat3D.Bonded.GradientInput
import SlabHeat3D.Bonded.GradientMixCost
import SlabHeat3D.Bonded.GradientMixing
import SlabHeat3D.Bonded.GradientPair
import SlabHeat3D.Bonded.GradientPairContinuity
import SlabHeat3D.Bonded.GradientPath
import SlabHeat3D.Bonded.GradientPathMoments
import SlabHeat3D.Bonded.GradientRestart
import SlabHeat3D.Bonded.GradientStationary
import SlabHeat3D.Bonded.GradientTimeCost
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
local notation "Z" => Measure.prod ρ P
local notation "N" => gradientNoiseRecord (n:=n) (M:=M)

def diffusionCorrelation (ν g ε : ℝ) (c : Conf) (h : ℝ) (T : ℝ≥0) (f l : Ph → ℝ) (s : ℝ) :=
  ∫ z,f (gradientEndpoint ν g ε c h (N T z.2) s z.1)*l z.1 ∂((staticLaw ν g ε c h).prod P)

def diffusionRate (ν g ε : ℝ) (c : Conf) (h : ℝ) (T : ℝ≥0) (f l : Ph → ℝ) (s : ℝ) :=
  ∫ z,gradientPair ν g ε c h f l s z.1 (N T z.2) ∂((staticLaw ν g ε c h).prod P)

private theorem unit_test {f : Ph → ℝ} {x : Ph} {r : ℝ} (d : ‖fderiv ℝ f x‖≤r)
    (v : Ph) (hv : ‖v‖≤1) : |fderiv ℝ f x v|≤r := by
  rw [←Real.norm_eq_abs]
  exact ((fderiv ℝ f x).le_opNorm v).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans d)

include hν hg he hc hh
set_option maxHeartbeats 500000 in
/-- Domination on the whole time interval uses no invariant-law hypothesis. -/
theorem diffusion_continuous (T : ℝ≥0) {f l : Ph → ℝ} (hf : TG f) (hl : TG l) :
    ContinuousOn (diffusionCorrelation ν g ε c h T f l) (W T) ∧
    ContinuousOn (diffusionRate ν g ε c h T f l) (W T) := by
  letI := static_probability hν hg he c hc hh
  obtain ⟨D,d,e⟩ := gradient_prepared_moments hν hg he c hc hh T
  obtain ⟨A,a,u⟩ := moment_test_bound d hf
  obtain ⟨B,r,v⟩ := moment_test_bound
    (moment_pull (static_norm_moments hν hg he c hc hh)
      (show MeasurePreserving Prod.fst Z ρ from measurePreserving_fst)) hl
  have m : Measurable (fun z : Ph × Ω => (z.1,N T z.2)) := measurable_fst.prodMk ((gradient_noise_measurable T).comp measurable_snd)
  constructor
  · apply continuousOn_of_dominated (bound:=fun z => A z*B z)
    · exact fun t _ => ((hf.1.continuous.measurable.comp
        ((continuous_gradient_endpoint hg he c hc hh t).measurable.comp m)).mul
        (hl.1.continuous.measurable.comp measurable_fst)).aestronglyMeasurable
    · exact fun t ht => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (u z _ (e z t ht)).1 (v z _ le_rfl).1 (abs_nonneg _) (a.pos z)
    · exact moment_integrable (moment_mul a r)
    · exact ae_of_all _ fun z =>
        ((hf.1.continuous.comp_continuousOn
          (gradient_record_drive hg he c hc hh z.1 z.2 T).1).mul continuousOn_const)
  · let C := fun z => A z*B z+A z*B z
    have dC : MomentBound Z C := moment_add (moment_mul a r) (moment_mul a r)
    have pc := continuous_gradient_pair (ν:=ν) (T:=T) hg he c hc hh hf hl
    apply continuousOn_of_dominated (bound:=fun z => ∑ _i : I,∑ _j : I,C z)
    · intro t _
      have e := pc.comp ((continuous_const (y:=t)).prodMk continuous_id)
      exact (e.measurable.comp m).aestronglyMeasurable
    · intro t ht
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs]
      apply (gradient_pair_bound hν hg he c hc hh hf l _ _ ht).trans
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have q := (u z _ (e z t ht)).2
      have p := (v z _ le_rfl).2
      have aux {k x y : ℝ} (hk : k≤1) (hx : |x|≤A z) (hy : |y|≤B z) :
          k * |x| * |y|≤A z*B z :=
        mul_le_mul (((mul_le_of_le_one_left (abs_nonneg _) hk)).trans hx) hy
          (abs_nonneg _) (a.pos z)
      apply add_le_add
      · exact aux ((le_abs_self _).trans ((bare_heat_decay hν hg j ht.1 i).trans
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) ht.1)))))
          (unit_test q _ (phase_unit_bounds i).1) (unit_test p _ (phase_unit_bounds j).1)
      · apply aux _ (unit_test q _ (phase_unit_bounds i).2) (unit_test p _ (phase_unit_bounds j).2)
        split
        · simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
        · simp
    · exact moment_integrable (moment_sum univ (fun _ : I => fun z => ∑ _ : I,C z)
        (fun _ => moment_sum univ (fun _ : I => C) (fun _ => dC)))
    · refine ae_of_all _ fun z => ?_
      exact (pc.comp (continuous_id.prodMk (continuous_const (y:=(z.1,N T z.2))))).continuousOn

end
end SlabHeat3D.Bonded
