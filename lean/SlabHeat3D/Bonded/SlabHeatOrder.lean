import SlabHeat3D.SlabHeatOrder
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.HartreeSlab
import SlabHeat3D.Bonded.Preparation
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.SlabGreenComparison
import SlabHeat3D.Bonded.SlabParabolic
import SlabHeat3D.Bonded.SlabStiffnessRows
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
local notation "W" => Set.Icc (0:ℝ)

/-- The position equation in R7, with the additional diagonal damping
along the trajectory. The interval can end at any finite stopping time. -/
def FollowsKilledHeat (ν g T : ℝ) (d u : ℝ → Conf) : Prop :=
  ∀ t ∈ W T,∀ i,HasDerivWithinAt (fun s => u s i)
    (-(hartreeMatrix ν g 0 (0 : Conf) *ᵥ u t) i-d t i*u t i) (W T) t

variable {T : ℝ} {d u : ℝ → Field n M}
variable (hd : ∀ t ∈ W T,∀ i,0≤d t i) (hu : FollowsKilledHeat ν g T d u)

include hu in
theorem killed_heat_neg : FollowsKilledHeat ν g T d (fun t => -u t) := by
  intro t ht i
  apply (hu t ht i).neg.congr_deriv
  simp only [mulVec_neg,Pi.neg_apply]
  ring

include hν hg hd hu
theorem killed_heat_nonneg (init : ∀ i,0≤u 0 i) {s : ℝ} (hs : s ∈ W T) (j : I) :
    0≤u s j := by
  apply slab_parabolic_nonneg hν hg u
    (fun t i => -(K *ᵥ u t) i-d t i*u t i) init hu _ hs j
  intro t ht i hn
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hd t ht i) hn.le))

theorem killed_heat_upper {v : ℝ → Conf} (hv : FollowsKilledHeat ν g T 0 v)
    (pos : ∀ t ∈ W T,∀ i,0≤v t i) (init : ∀ i,u 0 i≤v 0 i)
    {s : ℝ} (hs : s ∈ W T) (j : I) : u s j≤v s j := by
  apply slab_parabolic_compare hν hg u v
    (fun t i => -(K *ᵥ u t) i-d t i*u t i)
    (fun t i => -(K *ᵥ v t) i-(0 : ℝ → Conf) t i*v t i) init hu hv _ hs j
  intro t ht i hn
  simp only [Pi.zero_apply,zero_mul,sub_zero]
  linarith only [mul_nonneg (hd t ht i) ((pos t ht i).trans hn.le)]

omit hν hg hd hu in
theorem bare_constant_heat (R : ℝ) :
    FollowsKilledHeat (n:=n) (M:=M) ν g T 0 (fun t _ => R*Real.exp (-(ν^2*t))) := by
  intro t _ i
  apply (((((hasDerivAt_id' t).const_mul (ν^2)).neg.exp).const_mul R).hasDerivWithinAt).congr_deriv
  have a := stiffness_row_mass ν g 0 (0 : Conf) i
  simp only [mul_zero,zero_mul,add_zero] at a
  simp only [mulVec,dotProduct,←Finset.sum_mul,a,Pi.neg_apply,Pi.zero_apply,zero_mul]
  ring

theorem killed_heat_contraction {R : ℝ} (hr : 0≤R) (init : ∀ i,|u 0 i|≤R)
    {s : ℝ} (hs : s ∈ W T) (j : I) : |u s j|≤R*Real.exp (-(ν^2*s)) := by
  have pos (t : ℝ) (_ : t ∈ W T) (_ : I) : 0≤R*Real.exp (-(ν^2*t)) := by positivity
  refine abs_le.mpr ⟨neg_le.mp ?_,killed_heat_upper hν hg hd hu (bare_constant_heat R)
    pos (fun i => by simpa using (abs_le.mp (init i)).2) hs j⟩
  exact killed_heat_upper hν hg hd (killed_heat_neg hu) (bare_constant_heat R) pos
    (fun i => by simpa using neg_le.mpr (abs_le.mp (init i)).1) hs j

end
end SlabHeat3D.Bonded
