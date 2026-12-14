import SlabHeat3D.Nonexplosion
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.PotentialWork
import SlabHeat3D.Bonded.Preparation
import SlabHeat3D.Bonded.PreparedMoment
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.Trajectory
/-! A pathwise finite-horizon bound independent of the cutoff radius. Subtract
only the momentum forcing; the shifted phase has an ordinary time derivative. -/
namespace SlabHeat3D.Bonded
open Set Metric
open scoped ContDiff NNReal
noncomputable section
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]

theorem phase_norm_of_energy_le {ν g ε A : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
    {x : Phase n M} (hA : energy ν g ε x ≤ A) :
    ‖x‖ ≤ max (Real.sqrt (2*A)/ν) (Real.sqrt (2*A)) := by
  have h := (energy_coercive ν hg hε x).trans hA
  have hk : 0 ≤ ∑ i, x.2 i ^ 2/2 := by positivity
  have hq : 0 ≤ ∑ i, ν^2*x.1 i ^ 2/2 := by positivity
  rw [Prod.norm_def]
  apply max_le_max
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (le_div_iff₀ hν).mpr
    apply Real.le_sqrt_of_sq_le
    have hp : ν^2 * x.1 i ^ 2/2 ≤ ∑ j, ν^2*x.1 j ^ 2/2 :=
      Finset.single_le_sum (fun (j : Site n M) _ => (show 0 ≤ ν^2*x.1 j^2/2 by positivity)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs,mul_pow,sq_abs]
    nlinarith only [hp,h,hk]
  · apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    have hp : x.2 i ^ 2/2 ≤ ∑ j, x.2 j ^ 2/2 :=
      Finset.single_le_sum (fun (j : Site n M) _ => (show 0 ≤ x.2 j^2/2 by positivity)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs,sq_abs]
    linarith

private theorem energy_nonneg (ν : ℝ) {g ε : ℝ} (hg : 0 ≤ g) (hε : 0 ≤ ε)
    (x : Phase n M) : 0 ≤ energy ν g ε x :=
  (show 0 ≤ (∑ s, x.2 s^2/2) + ∑ s, ν^2*x.1 s^2/2 by positivity).trans (energy_coercive ν hg hε x)

end
end SlabHeat3D.Bonded
