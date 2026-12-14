import SlabHeat3D.IntegratedBareHeat
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.BareHeatKernel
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

local notation "H" => bareHeat ν g
include hν hg

/-- The primitive is -K⁻¹ exp(-tK), taken entry by entry. -/
theorem inverse_heat_deriv (i j : I) (t : ℝ) :
    HasDerivAt (fun s => -(K⁻¹ *ᵥ H j s) i) (H j t i) t := by
  have hp := physical_hartree_posDef (n:=n) (M:=M) hν hg (le_refl (0:ℝ))
    (v:=0) (fun _ => le_rfl)
  have a := (K⁻¹.mulVecLin.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t
    (bare_heat_deriv (ν:=ν) (g:=g) j t)
  change HasDerivAt (fun s => K⁻¹ *ᵥ H j s) (K⁻¹ *ᵥ -(K *ᵥ H j t)) t at a
  rw [mulVec_neg,mulVec_mulVec,nonsing_inv_mul K ((K).isUnit_iff_isUnit_det.mp hp.isUnit),
    one_mulVec] at a
  simpa only [Pi.neg_apply,neg_neg] using (hasDerivAt_pi.mp a i).neg

theorem inverse_heat_limit (i j : I) :
    Tendsto (fun s => -(K⁻¹ *ᵥ H j s) i) atTop (𝓝 0) := by
  have a := tendsto_finset_sum Finset.univ (fun k _ =>
    (bare_heat_tendsto hν hg j k).const_mul (K⁻¹ i k))
  simpa only [mul_zero,Finset.sum_const_zero,neg_zero] using a.neg

theorem bare_heat_integrable (i j : I) :
    IntegrableOn (fun t => H j t i) (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ => inverse_heat_deriv hν hg i j t)
    (fun _ ht => bare_heat_nonneg hν hg j (le_of_lt ht) i) (inverse_heat_limit hν hg i j)

theorem bare_heat_integral (i j : I) :
    (∫ t in Set.Ioi (0:ℝ),H j t i)=K⁻¹ i j := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => inverse_heat_deriv hν hg i j t)
    (fun _ ht => bare_heat_nonneg hν hg j (le_of_lt ht) i) (inverse_heat_limit hν hg i j),
    bare_heat_initial,mulVec_single_one,zero_sub,neg_neg]
  rfl

end
end SlabHeat3D.Bonded
