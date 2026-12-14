import SlabHeat3D.GradientBarrier
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.GradientDrift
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
local notation "Conf" => Field n M
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

variable {T B : ℝ}

private theorem cutoff_sign {a b d f : ℝ} (ha : |a|=1) (hb : |b|≤B)
    (hd : 0≤d) (hd' : d≤1) (hf : a*b≤a*f) : -B≤a*(d*f) := by
  have p : |a*b|≤B := by rwa [abs_mul,ha,one_mul]
  have e : 0≤B := (abs_nonneg _).trans hb
  rw [mul_left_comm]
  exact (show -B≤d*(-B) by nlinarith only [mul_nonneg (sub_nonneg.mpr hd') e]).trans
    (mul_le_mul_of_nonneg_left ((abs_le.mp p).1.trans hf) hd)

variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "b" => gradientDrift ν g ε c h

include hg he hc hh in
theorem gradient_position_inward (x w : Ph) (a : ℝ) (i : I)
    (hn : a*(x.1-w.1) i<0) (hm : ∀ k,a*(x.1-w.1) i≤a*(x.1-w.1) k) :
    a*(b w).1 i≤a*(b x).1 i := by
  have k := open_hartree_minimum ν g 0 hg 0 (a • (x.1-w.1)) i hm
  simp only [mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_zero,zero_mul,add_zero] at k
  have e := mul_nonpos_of_nonneg_of_nonpos (gradient_secant_nonneg he c hc hh x.1 w.1 i) hn.le
  have z := k.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn.le)
  rw [←sub_nonneg,←mul_sub,gradient_drift_difference]
  simp only [Pi.sub_apply] at e
  linarith only [e,z]

include hg he hc hh in
theorem gradient_cut_bound (X w : ℝ → Ph) (d : ℝ → ℝ)
    (hd : ∀ t,0≤d t ∧ d t≤1) (hb : 0≤B) (hw : ∀ t ∈ W T,‖b (w t)‖≤B)
    (init : X 0=w 0)
    (diff : ∀ t ∈ W T,HasDerivWithinAt (fun s => X s-w s) (d t • b (X t)) (W T) t)
    {s : ℝ} (hs : s ∈ W T) : ‖X s-w s‖≤(B+1)*s := by
  rw [Prod.norm_def]
  apply max_le
  · apply compensated_barrier (fun t => (X t).1-(w t).1)
      (fun t => d t • (b (X t)).1) hb (by simp [init])
      (fun t ht => hasDerivWithinAt_pi.mp (diff t ht).fst) _ hs
    intro t ht a ha i hn hm
    apply cutoff_sign ha («b»:=(b (w t)).1 i) _ (hd t).1 (hd t).2
      (gradient_position_inward hg he c hc hh _ _ a i hn hm)
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (b (w t)).1 i).trans ((le_max_left ‖(b (w t)).1‖ ‖(b (w t)).2‖).trans (hw t ht))
  · apply compensated_barrier (fun t => (X t).2-(w t).2)
      (fun t => d t • (b (X t)).2) hb (by simp [init])
      (fun t ht => hasDerivWithinAt_pi.mp (diff t ht).snd) _ hs
    intro t ht a ha i hn _
    apply cutoff_sign ha («b»:=(b (w t)).2 i) _ (hd t).1 (hd t).2 _
    · simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (b (w t)).2 i).trans ((le_max_right ‖(b (w t)).1‖ ‖(b (w t)).2‖).trans (hw t ht))
    · rw [gradient_drift_momentum,gradient_drift_momentum,Pi.neg_apply,Pi.neg_apply]
      change a*((X t).2 i-(w t).2 i)<0 at hn
      linarith only [hn]

end
end SlabHeat3D.Bonded
