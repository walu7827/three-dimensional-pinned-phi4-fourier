import SlabHeat3D.SiteTestMoments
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
import SlabHeat3D.Bonded.StaticEvenMoments
import SlabHeat3D.Bonded.StaticInterpolation
import SlabHeat3D.Bonded.StaticMaximum
import SlabHeat3D.Bonded.StaticNormalization
import SlabHeat3D.Bonded.StaticParts
import SlabHeat3D.Bonded.StaticScore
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

omit [NeZero M] in
private theorem radius_power (i : I) (x : Ph) (k : ℕ) :
    (siteRadius i x^4)^(2*k)≤1+x.1 i^(2*(4*k))+x.2 i^(2*(4*k)) := by
  have a : 0≤x.1 i^(2*(4*k)) := by rw [pow_mul]; positivity
  have b : 0≤x.2 i^(2*(4*k)) := by rw [pow_mul]; positivity
  have even : Even (2*(4*k)) := even_two.mul_right _
  rw [←pow_mul,show 4*(2*k)=2*(4*k) by omega,siteRadius]
  rcases max_choice (1:ℝ) (max |x.1 i| |x.2 i|) with e|e
  · rw [e,one_pow]; linarith
  · rw [e]
    rcases max_choice |x.1 i| |x.2 i| with t|t <;> rw [t,even.pow_abs] <;> linarith

include hν hg he hc hh in
theorem local_even_bound {D : ℝ} (hd : 0≤D) {i : I} {f : Ph → ℝ}
    (hf : TG f) (hb : ∀ x,|f x|≤D*siteRadius i x^4) {k r : ℕ} (hk : k≤r) :
    (∫ x,f x^(2*k) ∂μ h)≤siteMomentCost ν D r^(2*k) := by
  by_cases hz : k=0
  · letI := static_probability hν hg he c hc hh
    simp [hz]
  letI := static_probability hν hg he c hc hh
  have ia : Integrable (fun x => x.1 i^(2*(4*k))) (μ h) :=
    static_integrable hν hg he c hc hh ((phase_position_temperate i).pow _)
  have ib : Integrable (fun x => x.2 i^(2*(4*k))) (μ h) :=
    static_integrable hν hg he c hc hh ((phase_momentum_temperate i).pow _)
  let R := momentScale ν (4*r)
  have hR : 1≤R := moment_scale_one _ _
  have u : momentScale ν (4*k)^(4*k)≤R^(4*k) :=
    pow_le_pow_left₀ (zero_le_one.trans (moment_scale_one _ _))
      (moment_scale_mono _ (by omega)) _
  obtain ⟨a,b⟩ := static_even_moments hν hg he c hc hh (4*k) i
  have j : Integrable (fun x => f x^(2*k)) (μ h) := static_integrable hν hg he c hc hh (hf.pow _)
  have ic : Integrable (fun _ : Ph => (1:ℝ)) (μ h) := integrable_const _
  have t := integral_mono j (((ic.add ia).add ib).const_mul (D^(2*k)))
    (by
      intro x
      dsimp only [Pi.add_apply]
      rw [←(even_two.mul_right k).pow_abs (f x)]
      apply (pow_le_pow_left₀ (abs_nonneg _) (hb x) _).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (radius_power i x k) (by positivity))
  have iqa : Integrable (fun x => 1+x.1 i^(2*(4*k))) (μ h) := ic.add ia
  dsimp only [Pi.add_apply] at t
  rw [integral_const_mul,integral_add iqa ib,integral_add ic ia] at t
  simp only [integral_const,probReal_univ,one_smul] at t
  have l : 3≤(3:ℝ)^(2*k) := by
    simpa using pow_le_pow_right₀ (show (1:ℝ)≤3 by norm_num) (show 1≤2*k by omega)
  have m : 1≤R^(4*k) := one_le_pow₀ hR
  apply t.trans
  change _≤(3*D*R^2)^(2*k)
  rw [mul_pow,mul_pow,←pow_mul,show 2*(2*k)=4*k by omega,mul_comm ((3:ℝ)^(2*k)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have p := mul_le_mul_of_nonneg_right l (zero_le_one.trans m)
  linarith only [p,m,a.trans u,b.trans u]


end
end SlabHeat3D.Bonded
