import SlabHeat3D.GradientPathMoments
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
import SlabHeat3D.Bonded.GradientPath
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
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "Ω" => GradientNoise n M
local notation "P" => gradientNoiseLaw n M
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "ρ" => staticLaw ν g ε c h
local notation "b" => gradientDrift ν g ε c h
local notation "E" => gradientEndpoint ν g ε c h

variable {T : ℝ≥0}
include hg he hc hh

/-- Uniform on the whole finite interval and on an entire ball of
initial conditions, before stationarity is known. -/
theorem gradient_window_moments {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {A : Z → ℝ} (a : MomentBound μ A)
    {w : Z → GradientNoise n M} (hw : MeasurePreserving w μ P) (T : ℝ≥0) :
    ∃ D,MomentBound μ D ∧ ∀ z x,‖x‖≤A z → ∀ t ∈ W T,
      ‖E (gradientNoiseRecord T (w z)) t x‖≤D z := by
  let L := T+1
  have tl : T≤L := le_add_of_nonneg_right (by simp)
  have p : 0<L := by unfold L; positivity
  have r := moment_add a (moment_pull (gradient_noise_moments L p) hw)
  obtain ⟨B,d,e⟩ := moment_drift_bound (ν:=ν) (g:=g) (ε:=ε) (h:=h) c r
  refine ⟨_,moment_add r (moment_mul (moment_add d (moment_constant zero_le_one))
    (moment_constant T.coe_nonneg)),?_⟩
  intro z x hx t ht
  let U := extendRecord (gradientPath ν g ε c h (gradientNoiseRecord T (w z)) x)
  let V := fun s => x+(gradientDrive (w z) s-gradientDrive (w z) 0)
  have v (s : ℝ) (hs : s ∈ W T) : ‖V s‖≤A z+gradientNoiseSize L (w z) :=
    (norm_add_le ..).trans (add_le_add hx (gradient_drive_bound (w z) (T:=L)
      ⟨hs.1,hs.2.trans (show (T:ℝ)≤L from tl)⟩))
  have u := gradient_record_drive (ν:=ν) hg he c hc hh x (w z) T
  have recV : IsRecord b V (V 0) T U := by
    refine ⟨u.1,fun s hs => ?_⟩
    have q : U s=x+(∫ r in (0:ℝ)..s,b (U r))+(gradientDrive (w z) s-gradientDrive (w z) 0) :=
      u.2 s hs
    rw [q]
    unfold V
    abel
  have init : U 0=V 0 := by simpa using recV.2 0 ⟨le_rfl,T.coe_nonneg⟩
  have bd := gradient_cut_bound hg he c hc hh U V (fun _ => 1)
    (fun _ => ⟨zero_le_one,le_rfl⟩) (d.pos z) (fun s hs => e z _ (v s hs)) init
    (fun s hs => by
      rw [one_smul]
      exact gradient_record_deriv (smooth_gradient_drift c).continuous recV hs) ht
  have q := norm_add_le (V t) (U t-V t)
  rw [show V t+(U t-V t)=U t by abel] at q
  exact q.trans (add_le_add (v t ht) (bd.trans
    (mul_le_mul_of_nonneg_left ht.2 (add_nonneg (d.pos z) zero_le_one))))

include hν in
theorem gradient_prepared_moments (T : ℝ≥0) :
    ∃ D,MomentBound ((ρ).prod P) D ∧ ∀ (z : Ph × Ω) t,t ∈ W T →
      ‖E (gradientNoiseRecord T z.2) t z.1‖≤D z := by
  letI := static_probability hν hg he c hc hh
  have a : MomentBound ((ρ).prod P) (fun z => ‖z.1‖) :=
    moment_pull (u:=Prod.fst) (static_norm_moments hν hg he c hc hh) measurePreserving_fst
  obtain ⟨D,d,e⟩ := gradient_window_moments (ν:=ν) hg he c hc hh a
    (measurePreserving_snd (μ:=ρ) (ν:=P)) T
  exact ⟨D,d,fun z => e z _ le_rfl⟩

end
end SlabHeat3D.Bonded
