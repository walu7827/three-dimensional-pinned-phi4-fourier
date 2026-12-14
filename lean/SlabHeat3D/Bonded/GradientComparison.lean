import SlabHeat3D.GradientComparison
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.BareHeatKernel
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.GradientBarrier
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
local notation "J" => Set.Icc (0:ℝ) (T:ℝ)
local notation "R" => ThermalRecord n M T
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)

local notation "X" => gradientPath ν g ε c h
local notation "Y" => gradientTangent ν g ε c h
include hg he hc hh

theorem gradient_tangent_initial (w : R) (x v : Ph) :
    extendRecord (Y w x v) 0=v := by
  simpa using gradient_tangent_record hg he c hc hh w x v (s:=0) ⟨le_rfl,T.coe_nonneg⟩

theorem gradient_tangent_position (w : R) (x v : Ph) :
    FollowsKilledHeat ν g T
      (fun s => gradientDamping ε c h (extendRecord (X w x) s).1)
      (fun s => (extendRecord (Y w x v) s).1) := by
  intro t ht i
  have a := gradient_tangent_deriv (ν:=ν) hg he c hc hh w x v ht
  rw [gradient_drift_linearization] at a
  exact hasDerivWithinAt_pi.mp a.fst i

theorem gradient_tangent_momentum (w : R) (x v : Ph) {s : ℝ} (hs : s ∈ J) (i : I) :
    (extendRecord (Y w x v) s).2 i=Real.exp (-s)*v.2 i := by
  have e (t : ℝ) (ht : t ∈ J) := gradient_tangent_deriv (ν:=ν) hg he c hc hh w x v ht
  have a := momentum_relaxation (f:=fun r => (extendRecord (Y w x v) r).2 i)
    (fun t ht => by
      have d := e t ht
      rw [gradient_drift_linearization] at d
      exact hasDerivWithinAt_pi.mp d.snd i) hs
  dsimp only at a
  rwa [gradient_tangent_initial hg he c hc hh] at a

include hν
/-- R7 §2, proof of (58). These are actual initial derivatives for the
full auxiliary diffusion, for every continuous realization of its drive. -/
theorem gradient_jacobian_comparison (w : R) (x : Ph) {s : ℝ} (hs : s ∈ J) (i j : I) :
    let q := extendRecord (Y w x (Pi.single j 1,0)) s
    let p := extendRecord (Y w x (0,Pi.single j 1)) s
    (0≤q.1 i ∧ q.1 i≤bareHeat ν g j s i) ∧ q.2 i=0 ∧ p.1 i=0 ∧
      p.2 i=Real.exp (-s)*(if i=j then 1 else 0) := by
  have hd (t : ℝ) (_ : t ∈ J) (k : I) :=
    gradient_damping_nonneg he c hc hh (extendRecord (X w x) t).1 k
  refine ⟨killed_heat_column hν hg hd
    (gradient_tangent_position hg he c hc hh w x _) j ?_ hs i,?_,?_,?_⟩
  · rw [gradient_tangent_initial hg he c hc hh]
  · simp [gradient_tangent_momentum hg he c hc hh w x _ hs]
  · have z := killed_heat_contraction hν hg hd
      (gradient_tangent_position hg he c hc hh w x (0,Pi.single j 1)) le_rfl
      (by simp [gradient_tangent_initial hg he c hc hh]) hs i
    simpa using z
  · rw [gradient_tangent_momentum hg he c hc hh w x _ hs]
    simp [Pi.single_apply]

end
end SlabHeat3D.Bonded
