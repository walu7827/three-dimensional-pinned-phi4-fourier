import SlabHeat3D.GradientStationary
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.BareHeatKernel
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.GradientBarrier
import SlabHeat3D.Bonded.GradientComparison
import SlabHeat3D.Bonded.GradientCurve
import SlabHeat3D.Bonded.GradientDrift
import SlabHeat3D.Bonded.GradientExistence
import SlabHeat3D.Bonded.GradientInput
import SlabHeat3D.Bonded.GradientPair
import SlabHeat3D.Bonded.GradientPath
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
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open scoped ContDiff NNReal
variable {T : ℝ≥0}
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {x y : Ω → Phase n M}
local notation "ρ" => staticLaw ν g ε c h
local notation "TG" => Function.HasTemperateGrowth

private theorem squared_marginal {σ : Measure Ph} (hx : MeasurePreserving x μ σ)
    {f : Ph → ℝ} (hf : TG f) :
    (∫ z,|f (x z)|^2 ∂μ)=∫ a,f a^2 ∂σ := by
  simp only [sq_abs]
  conv_rhs => rw [←hx.map_eq]
  exact (integral_map hx.measurable.aemeasurable (hf.1.continuous.pow 2).aestronglyMeasurable).symm

include hν hg he hc hh
theorem stationary_gradient_product (hx : MeasurePreserving x μ ρ) (hy : MeasurePreserving y μ ρ)
    {f l : Ph → ℝ} (hf : TG f) (hl : TG l) {a : ℝ} (ha : 0≤a) :
    Integrable (fun z => a*|f (y z)| * |l (x z)|) μ ∧
    (∫ z,a*|f (y z)| * |l (x z)| ∂μ)≤a*Real.sqrt (∫ u,f u^2 ∂ρ)*Real.sqrt (∫ u,l u^2 ∂ρ) := by
  have m {v : Ω → Ph} (hv : MeasurePreserving v μ ρ) {k : Ph → ℝ} (hk : TG k) :
      MemLp (fun z => |k (v z)|) 2 μ := by
    apply MemLp.abs
    apply (memLp_two_iff_integrable_sq
      (hk.1.continuous.measurable.comp hv.measurable).aestronglyMeasurable).mpr
    exact hv.integrable_comp_of_integrable (static_integrable hν hg he c hc hh (hk.pow 2))
  have p := m hy hf
  have q := m hx hl
  have z := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (f:=fun z => |f (y z)|) (g:=fun z => |l (x z)|)
    (ae_of_all _ (fun _ => abs_nonneg _)) (ae_of_all _ (fun _ => abs_nonneg _))
    (by simpa using p) (by simpa using q)
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow,squared_marginal hy hf,squared_marginal hx hl] at z
  simp only [mul_assoc]
  refine ⟨(p.integrable_mul q).const_mul a,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left z ha

theorem stationary_gradient_cost (hx : MeasurePreserving x μ ρ) (hy : MeasurePreserving y μ ρ)
    {f l : Ph → ℝ} (hf : TG f) (hl : TG l) {s : ℝ} (hs : 0≤s) :
    let A := fun z => gradientCost ν g s
      (fun i => |positionD i f (y z)|) (fun i => |momentumD i f (y z)|)
      (fun i => |positionD i l (x z)|) (fun i => |momentumD i l (x z)|)
    Integrable A μ ∧ (∫ z,A z ∂μ)≤gradientCost ν g s
      (positionSize ρ f) (momentumSize ρ f) (positionSize ρ l) (momentumSize ρ l) := by
  have q (i j : I) := stationary_gradient_product hν hg he c hc hh hx hy
    (phase_direction_temperate hf (Pi.single i 1,0))
    (phase_direction_temperate hl (Pi.single j 1,0)) (bare_heat_nonneg hν hg j hs i)
  have p (i j : I) := stationary_gradient_product hν hg he c hc hh hx hy
    (phase_direction_temperate hf (momentumDirection i))
    (phase_direction_temperate hl (momentumDirection j))
    (show 0≤Real.exp (-s)*(if i=j then (1:ℝ) else 0) by split <;> positivity)
  have d (i j : I) : Integrable (fun z => bareHeat ν g j s i*|positionD i f (y z)| *
      |positionD j l (x z)| + (Real.exp (-s)*(if i=j then 1 else 0))*
      |momentumD i f (y z)| * |momentumD j l (x z)|) μ := (q i j).1.add (p i j).1
  dsimp only [gradientCost]
  refine ⟨integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => d i j)),?_⟩
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => d i j))]
  apply Finset.sum_le_sum
  intro i _
  rw [integral_finset_sum _ (fun j _ => d i j)]
  apply Finset.sum_le_sum
  intro j _
  unfold positionD momentumD
  rw [integral_add (q i j).1 (p i j).1]
  exact add_le_add (q i j).2 (p i j).2

end
end SlabHeat3D.Bonded
