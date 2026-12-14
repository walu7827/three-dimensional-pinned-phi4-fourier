import SlabHeat3D.BareHeatKernel
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.HartreeSlab
import SlabHeat3D.Bonded.Preparation
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.SlabGreenComparison
import SlabHeat3D.Bonded.SlabHeatOrder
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

/-- Apply exp(-tK) to the j-th coordinate vector of the free slab. -/
def bareHeat (ν g : ℝ) (j : I) (t : ℝ) : Conf :=
  linearProp (-(hartreeMatrix ν g 0 (0 : Conf)).mulVecLin.toContinuousLinearMap)
    t (Pi.single j 1)

local notation "H" => bareHeat ν g
theorem bare_heat_initial (j : I) : H j 0=Pi.single j 1 := linear_prop_zero _ _

theorem bare_heat_deriv (j : I) (t : ℝ) :
    HasDerivAt (H j) (-(K *ᵥ H j t)) t := by
  let L := -(K).mulVecLin.toContinuousLinearMap
  have e := (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t (Pi.single j 1))
  rw [map_zero,add_zero] at e
  exact e

theorem bare_heat_equation (j : I) (T : ℝ) : FollowsKilledHeat ν g T 0 (H j) := by
  intro t _ i
  simpa only [Pi.zero_apply,zero_mul,sub_zero,Pi.neg_apply] using
    (hasDerivAt_pi.mp (bare_heat_deriv (ν:=ν) (g:=g) j t) i).hasDerivWithinAt (s:=W T)

include hν hg
theorem bare_heat_nonneg (j : I) {t : ℝ} (ht : 0≤t) (i : I) : 0≤H j t i := by
  apply killed_heat_nonneg hν hg (fun _ _ _ => le_rfl) (bare_heat_equation j t) _ ⟨ht,le_rfl⟩
  intro k
  rw [bare_heat_initial,Pi.single_apply]
  split <;> norm_num

theorem bare_heat_decay (j : I) {t : ℝ} (ht : 0≤t) (i : I) :
    |H j t i|≤Real.exp (-(ν^2*t)) := by
  simpa only [one_mul] using killed_heat_contraction hν hg (fun _ _ _ => le_rfl)
    (bare_heat_equation j t) zero_le_one (by
      intro k
      rw [bare_heat_initial,Pi.single_apply]
      split <;> norm_num) (s:=t) ⟨ht,le_rfl⟩ i

theorem bare_heat_tendsto (j i : I) : Tendsto (fun t => H j t i) atTop (𝓝 0) := by
  have a := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (sq_pos_of_pos hν))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
    ((eventually_ge_atTop 0).mono fun _ ht => bare_heat_nonneg hν hg j ht i)
    ((eventually_ge_atTop 0).mono fun _ ht => (le_abs_self _).trans (bare_heat_decay hν hg j ht i))

/-- The comparison in R7 §2 holds on the closed interval of the
variational equation without an upper bound on the diagonal term. -/
theorem killed_heat_column {T : ℝ} {d u : ℝ → Conf}
    (hd : ∀ t ∈ W T,∀ i,0≤d t i) (hu : FollowsKilledHeat ν g T d u)
    (j : I) (init : u 0=Pi.single j 1) {s : ℝ} (hs : s ∈ W T) (i : I) :
    0≤u s i ∧ u s i≤H j s i := by
  refine ⟨killed_heat_nonneg hν hg hd hu ?_ hs i,
    killed_heat_upper hν hg hd hu (bare_heat_equation j T)
      (fun _ ht k => bare_heat_nonneg hν hg j ht.1 k) ?_ hs i⟩
  · intro k
    rw [init,Pi.single_apply]
    split <;> norm_num
  · intro k
    rw [init,bare_heat_initial]

end
end SlabHeat3D.Bonded
