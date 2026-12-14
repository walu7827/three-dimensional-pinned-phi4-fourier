import SlabHeat3D.GradientMixCost
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.BareHeatKernel
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.GradientBarrier
import SlabHeat3D.Bonded.GradientComparison
import SlabHeat3D.Bonded.GradientCoupling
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

local notation "TG" => Function.HasTemperateGrowth

/-- A polynomial majorant for the phase norm on each finite slab. -/
def mixRadius (x : Ph) := 1+energy 1 0 0 x

theorem mix_radius_growth : TG (mixRadius (n:=n) (M:=M)) :=
  (Function.HasTemperateGrowth.const _).add (phase_energy_temperate 1 0 0)

theorem mix_radius_bound (x : Ph) : ‖x‖≤mixRadius x := by
  have a := phase_norm_of_energy_le zero_lt_one (le_refl (0:ℝ)) (le_refl (0:ℝ))
    (x:=x) (le_refl _)
  have z : 0≤energy 1 0 0 x := le_trans (by positivity) (energy_coercive 1 le_rfl le_rfl x)
  rw [div_one,max_self] at a
  unfold mixRadius
  exact a.trans (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [sq_nonneg (energy 1 0 0 x)]⟩)

private theorem mix_max_cost (x y u v : Ph) (k : ℕ) :
    (1+max (max (mixRadius x) (mixRadius y)) (max (mixRadius u) (mixRadius v)))^k≤
      (1+mixRadius x)^k+(1+mixRadius y)^k+(1+mixRadius u)^k+(1+mixRadius v)^k := by
  have p (z : Ph) := pow_nonneg (add_nonneg zero_le_one
    ((norm_nonneg _).trans (mix_radius_bound z))) k
  rcases max_choice (max (mixRadius x) (mixRadius y)) (max (mixRadius u) (mixRadius v)) with e|e <;>
    rw [e]
  · rcases max_choice (mixRadius x) (mixRadius y) with d|d <;> rw [d] <;>
      linarith only [p x,p y,p u,p v]
  · rcases max_choice (mixRadius u) (mixRadius v) with d|d <;> rw [d] <;>
      linarith only [p x,p y,p u,p v]

theorem gradient_mix_cost {f l : Ph → ℝ} (hf : TG f) (hl : TG l) :
    ∃ (A : Ph → ℝ),TG A ∧ ∀ (x y u v : Ph) (r : ℝ),0≤r →
      ‖u-v‖≤r*‖x-y‖ → |(f u-f v)*l x|≤r*(A x+A y+A u+A v) := by
  obtain ⟨k,C,hC,d⟩ := hf.norm_iteratedFDeriv_le_uniform 1
  obtain ⟨j,D,hD,e⟩ := hl.norm_iteratedFDeriv_le_uniform 0
  let A := fun z : Ph => (2*C*D)*(1+mixRadius z)^(k+j+1)
  refine ⟨A,(Function.HasTemperateGrowth.const _).mul
    (((Function.HasTemperateGrowth.const (1:ℝ)).add mix_radius_growth).pow _),?_⟩
  intro x y u v r hr huv
  let L := max (max (mixRadius x) (mixRadius y)) (max (mixRadius u) (mixRadius v))
  have hx : ‖x‖≤L := (mix_radius_bound x).trans ((le_max_left ..).trans (le_max_left ..))
  have hy : ‖y‖≤L := (mix_radius_bound y).trans ((le_max_right ..).trans (le_max_left ..))
  have hu : ‖u‖≤L := (mix_radius_bound u).trans ((le_max_left ..).trans (le_max_right ..))
  have hv : ‖v‖≤L := (mix_radius_bound v).trans ((le_max_right ..).trans (le_max_right ..))
  have hL := (norm_nonneg x).trans hx
  have dl : |l x|≤D*(1+L)^j := by
    have a := e 0 le_rfl x
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at a
    exact a.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl hx) _) hD)
  have df : |f u-f v|≤C*(1+L)^k*‖u-v‖ := by
    apply (convex_closedBall (0 : Ph) L).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.1.differentiable (by simp) z) _
      (by simpa [Metric.mem_closedBall] using hv) (by simpa [Metric.mem_closedBall] using hu)
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    have a := d 1 le_rfl z
    rw [norm_iteratedFDeriv_one] at a
    exact a.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl hz) _) hC)
  have xy : ‖x-y‖≤2*(1+L) := by linarith only [norm_sub_le x y,hx,hy]
  rw [abs_mul]
  calc
    _≤(C*(1+L)^k*(r*(2*(1+L))))*(D*(1+L)^j) :=
      mul_le_mul (df.trans (mul_le_mul_of_nonneg_left
        (huv.trans (mul_le_mul_of_nonneg_left xy hr)) (by positivity))) dl
        (abs_nonneg _) (by positivity)
    _=r*((2*C*D)*(1+L)^(k+j+1)) := by rw [pow_succ,pow_add]; ring
    _≤_ := by
      unfold A
      simp only [←mul_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mix_max_cost x y u v _) (by positivity)) hr

end
end SlabHeat3D.Bonded
