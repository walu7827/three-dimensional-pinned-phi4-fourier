import SlabHeat3D.StaticNormalization
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.HartreePhysicalDrift
import SlabHeat3D.Bonded.HartreeSlab
import SlabHeat3D.Bonded.LatticePolynomial
import SlabHeat3D.Bonded.Nonexplosion
import SlabHeat3D.Bonded.PotentialWork
import SlabHeat3D.Bonded.Preparation
import SlabHeat3D.Bonded.PreparedMoment
import SlabHeat3D.Bonded.QuarticHessian
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.SlabGreenComparison
import SlabHeat3D.Bonded.StaticInterpolation
import SlabHeat3D.Bonded.Trajectory
namespace SlabHeat3D.Bonded
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)
local notation "J₀" => Set.Icc (0:ℝ) 1
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ J₀)
local notation "w" => staticWeight ν g ε c
local notation "Z" => staticMass ν g ε c
local notation "μ" => staticLaw ν g ε c

include hν hg he hc hh
theorem static_weight_finite : Integrable (w h) := by
  simpa using static_weight_integrable hν hg he c hc hh (Function.HasTemperateGrowth.const (1:ℝ))

theorem static_mass_pos : 0<Z h :=
  integral_exp_pos (static_weight_finite hν hg he c hc hh)

theorem static_probability : IsProbabilityMeasure (μ h) := by
  have hp := static_mass_pos hν hg he c hc hh
  have hi := (static_weight_finite hν hg he c hc hh).div_const (Z h)
  have hn (x : Ph) : 0≤w h x/Z h := div_nonneg (Real.exp_pos _).le hp.le
  constructor
  rw [staticLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),integral_div,
    show (∫ x,w h x)=Z h from rfl,div_self hp.ne',ENNReal.ofReal_one]

theorem static_expectation (f : Ph → ℝ) :
    (∫ x,f x ∂μ h)=(∫ x,w h x*f x)/Z h := by
  have hp := static_mass_pos hν hg he c hc hh
  have hn (x : Ph) : 0≤w h x/Z h := div_nonneg (Real.exp_pos _).le hp.le
  rw [staticLaw,integral_withDensity_eq_integral_toReal_smul
    ((static_weight_continuous ν g ε c h).measurable.div_const _).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),←integral_div]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
    ring)


end
end SlabHeat3D.Bonded
