import SlabHeat3D.GradientCoupling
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

open scoped ContDiff NNReal
variable {T : ℝ≥0}
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "b" => gradientDrift ν g ε c h

private theorem same_drive_deriv {L : ℝ} {w U V : ℝ → Ph} {x y : Ph} {f : Ph → Ph}
    (hf : Continuous f) (hu : IsRecord f w x L U) (hv : IsRecord f w y L V)
    {s : ℝ} (hs : s ∈ W L) :
    HasDerivWithinAt (fun t => U t-V t) (f (U s)-f (V s)) (W L) s := by
  have one {a : Ph} {Z : ℝ → Ph} (hz : IsRecord f w a L Z) :
      HasDerivWithinAt (fun t => Z t-w t) (f (Z s)) (W L) s := by
    let z := fun t => a+(w t-w 0)
    have eq : IsRecord f z (z 0) L Z := by
      refine ⟨hz.1,fun t ht => ?_⟩
      rw [hz.2 t ht]
      unfold z
      abel
    apply ((gradient_record_deriv hf eq hs).add_const (a-w 0)).congr_of_mem _ hs
    intro t _
    unfold z
    abel
  apply ((one hu).sub (one hv)).congr_of_mem _ hs
  intro t _
  simp only [Pi.sub_apply]
  abel

include hν hg he hc hh in
/-- Synchronous contraction for the uncut trajectories of R7. The
position and momentum estimates retain their separate decay rates. -/
theorem gradient_same_drive {L : ℝ} {w U V : ℝ → Ph} {x y : Ph}
    (hu : IsRecord b w x L U) (hv : IsRecord b w y L V)
    {s : ℝ} (hs : s ∈ W L) :
    ‖(U s).1-(V s).1‖≤‖x.1-y.1‖*Real.exp (-(ν^2*s)) ∧
      (U s).2-(V s).2=Real.exp (-s) • (x.2-y.2) := by
  have d (t : ℝ) (ht : t ∈ W L) := same_drive_deriv
    (smooth_gradient_drift c).continuous hu hv ht
  have hu₀ : U 0=x := by simpa using hu.2 0 ⟨le_rfl,hs.1.trans hs.2⟩
  have hv₀ : V 0=y := by simpa using hv.2 0 ⟨le_rfl,hs.1.trans hs.2⟩
  let D := fun t => gradientSecant ε c h (U t).1 (V t).1
  have q : FollowsKilledHeat ν g L D (fun t => (U t).1-(V t).1) := by
    intro t ht i
    have a := hasDerivWithinAt_pi.mp (d t ht).fst i
    apply a.congr_deriv
    exact gradient_drift_difference c _ _ _
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply killed_heat_contraction hν hg
      (fun _ _ => gradient_secant_nonneg he c hc hh _ _) q (norm_nonneg _) _ hs i
    intro k
    rw [hu₀,hv₀]
    exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ k)
  · funext i
    have a := momentum_relaxation (f:=fun t => ((U t).2-(V t).2) i)
      (fun t ht => by
        apply (hasDerivWithinAt_pi.mp (d t ht).snd i).congr_deriv
        simp only [Prod.snd_sub,gradient_drift_momentum,Pi.sub_apply,Pi.neg_apply,neg_sub]
        ring) hs
    dsimp only at a
    rw [hu₀,hv₀] at a
    exact a

end
end SlabHeat3D.Bonded
