import SlabHeat3D.PreparedMoment
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.Preparation
import SlabHeat3D.Bonded.Slab
namespace SlabHeat3D.Bonded
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]

theorem energy_coercive (ν : ℝ) {g ε : ℝ} (hg : 0 ≤ g) (hε : 0 ≤ ε) (x : Phase n M) :
    (∑ s, x.2 s ^ 2 / 2) + (∑ s, ν^2 * x.1 s ^ 2 / 2) ≤ energy ν g ε x := by
  unfold energy hamiltonian potential
  rw [Finset.sum_add_distrib]
  have h4 : 0 ≤ ∑ s : Site n M, ε * x.1 s ^ 4 / 4 := by positivity
  have hb : 0 ≤ g/2 * ((∑ j : Fin n, ∑ a : Face M, bondW j*(x.1 (j.succ,a) - x.1 (j.castSucc,a))^2) +
      ∑ s : Site n M, ((x.1 (s.1,shiftY s.2) - x.1 s)^2 +
        (x.1 (s.1,shiftZ s.2) - x.1 s)^2)) := by
    have : 0 ≤ ∑ j : Fin n, ∑ a : Face M, bondW j*(x.1 (j.succ,a) - x.1 (j.castSucc,a))^2 :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ => mul_nonneg (bondW_nonneg j) (sq_nonneg _)
    positivity
  linarith only [h4, hb]

theorem boltzmann_integrable {ν g ε β : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
    (hβ : 0 < β) : Integrable (fun x : Phase n M => Real.exp (-β * energy ν g ε x)) := by
  have hgauss (b : ℝ) (hb : 0 < b) :
      Integrable (fun x : Field n M => ∏ i, Real.exp (-b * x i ^ 2)) :=
    Integrable.fintype_prod (μ := fun _ => volume) (fun _ => integrable_exp_neg_mul_sq hb)
  apply ((hgauss (β * ν^2/2) (by positivity)).mul_prod (hgauss (β/2) (by positivity))).mono'
    ((continuous_const.mul (smooth_energy ν g ε).continuous).rexp.aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  change Real.exp _ ≤ (∏ i, Real.exp (-(β*ν^2/2) * x.1 i ^ 2)) *
    ∏ i, Real.exp (-(β/2) * x.2 i ^ 2)
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
  refine (mul_le_mul_of_nonpos_left (energy_coercive ν hg hε x) (neg_nonpos.mpr hβ.le)).trans_eq ?_
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

end
end SlabHeat3D.Bonded
