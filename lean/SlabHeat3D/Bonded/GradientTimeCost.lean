import SlabHeat3D.GradientTimeCost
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
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "K" => hartreeMatrix ν g 0 (0 : Conf)

include hν hg

theorem gradient_cost_integral (Q P U V : Conf) :
    IntegrableOn (fun t => gradientCost ν g t Q P U V) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0:ℝ),gradientCost ν g t Q P U V)=
      ∑ i,∑ j,(K⁻¹ i j*Q i*U j+(if i=j then (1:ℝ) else 0)*P i*V j) := by
  have a (i j : I) := ((bare_heat_integrable hν hg i j).integrable.mul_const (Q i)).mul_const (U j)
  have b (i j : I) := (((integrableOn_exp_neg_Ioi 0).integrable.mul_const
    (if i=j then (1:ℝ) else 0)).mul_const (P i)).mul_const (V j)
  have d (i j : I) : Integrable (fun t => bareHeat ν g j t i*Q i*U j+
      (Real.exp (-t)*(if i=j then 1 else 0))*P i*V j) (volume.restrict (Set.Ioi 0)) :=
    (a i j).add (b i j)
  unfold gradientCost
  refine ⟨integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => d i j)),?_⟩
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => d i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => d i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_add (a i j) (b i j)]
  simp only [integral_mul_const,bare_heat_integral hν hg,integral_exp_neg_Ioi,
    neg_zero,Real.exp_zero,one_mul]

theorem gradient_cost_nonneg (Q P U V : Conf) (hq : ∀ i,0≤Q i) (hp : ∀ i,0≤P i)
    (hu : ∀ i,0≤U i) (hv : ∀ i,0≤V i) {t : ℝ} (ht : 0≤t) :
    0≤gradientCost ν g t Q P U V := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  have a := bare_heat_nonneg hν hg j ht i
  have b := hq i
  have d := hp i
  have e := hu j
  have f := hv j
  split <;> positivity

end
end SlabHeat3D.Bonded
