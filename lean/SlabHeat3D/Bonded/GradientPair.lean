import SlabHeat3D.GradientPair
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
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open scoped ContDiff NNReal
variable {T : ℝ≥0}
local notation "J" => Set.Icc (0:ℝ) (T:ℝ)
local notation "R" => ThermalRecord n M T
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)

def gradientCost (ν g s : ℝ) (Q P U V : Conf) :=
  ∑ i,∑ j,(bareHeat ν g j s i*Q i*U j+
    (Real.exp (-s)*(if i=j then 1 else 0))*P i*V j)

def gradientEndpoint (ν g ε : ℝ) (c : Conf) (h : ℝ) (w : R) (s : ℝ) (x : Ph) :=
  extendRecord (gradientPath ν g ε c h w x) s

/-- Integrand before averaging the auxiliary noise in the R7
covariance identity. Differentiate in the initial state only. -/
def gradientPair (ν g ε : ℝ) (c : Conf) (h : ℝ) (f l : Ph → ℝ)
    (s : ℝ) (x : Ph) (w : R) :=
  let A := f ∘ gradientEndpoint ν g ε c h w s
  ∑ j,(positionD j A x*positionD j l x+momentumD j A x*momentumD j l x)

local notation "E" => gradientEndpoint ν g ε c h
local notation "Y" => gradientTangent ν g ε c h
include hg he hc hh

theorem gradient_pullback {f : Ph → ℝ} (hf : Function.HasTemperateGrowth f)
    (w : R) (s : ℝ) (x v : Ph) :
    fderiv ℝ (f ∘ E w s) x v=fderiv ℝ f (E w s x) (extendRecord (Y w x v) s) := by
  let L : R →L[ℝ] Ph := ContinuousMap.evalCLM ℝ (projIcc 0 (T:ℝ) T.coe_nonneg s)
  have d := L.hasFDerivAt.comp x
    (((smooth_gradient_path (ν:=ν) hg he c hc hh w).differentiable (by simp)) x).hasFDerivAt
  have z := ((hf.1.differentiable (by simp)) (E w s x)).hasFDerivAt.comp x d
  exact DFunLike.congr_fun z.fderiv v

include hν in
theorem gradient_pair_bound {f : Ph → ℝ} (hf : Function.HasTemperateGrowth f)
    (l : Ph → ℝ) (w : R) (x : Ph) {s : ℝ} (hs : s ∈ J) :
    |gradientPair ν g ε c h f l s x w|≤gradientCost ν g s
      (fun i => |positionD i f (E w s x)|) (fun i => |momentumD i f (E w s x)|)
      (fun i => |positionD i l x|) (fun i => |momentumD i l x|) := by
  unfold gradientCost
  rw [Finset.sum_comm]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  let q := extendRecord (Y w x (Pi.single j 1,0)) s
  let p := extendRecord (Y w x (0,Pi.single j 1)) s
  have e (i : I) := gradient_jacobian_comparison hν hg he c hc hh w x hs i j
  change |fderiv ℝ (f ∘ E w s) x (Pi.single j 1,0)*positionD j l x+
    fderiv ℝ (f ∘ E w s) x (0,Pi.single j 1)*momentumD j l x|≤_
  rw [gradient_pullback hg he c hc hh hf,gradient_pullback hg he c hc hh hf,
    fderiv_phase_sum,fderiv_phase_sum]
  have qz (i : I) : q.2 i=0 := (e i).2.1
  have pz (i : I) : p.1 i=0 := (e i).2.2.1
  change |((∑ i,q.1 i*positionD i f (E w s x))+(∑ i,q.2 i*momentumD i f (E w s x)))*
    positionD j l x+((∑ i,p.1 i*positionD i f (E w s x))+
    (∑ i,p.2 i*momentumD i f (E w s x)))*momentumD j l x|≤_
  simp only [qz,pz,zero_mul,Finset.sum_const_zero,zero_add,add_zero,Finset.sum_mul,
    ←Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  have a : |q.1 i|≤bareHeat ν g j s i :=
    (abs_of_nonneg (e i).1.1).le.trans (e i).1.2
  have d : |p.2 i|=Real.exp (-s)*(if i=j then 1 else 0) := by
    rw [show p.2 i=_ from (e i).2.2.2,abs_of_nonneg]
    split <;> positivity
  rw [d]
  gcongr

end
end SlabHeat3D.Bonded
