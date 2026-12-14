import SlabHeat3D.Preparation
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.Slab
/-! Existence of the finite-slab equilibrium preparation in the original
position and momentum Lebesgue coordinates, including all quartic and bond energies. -/
namespace SlabHeat3D.Bonded
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]
theorem weight_continuous (ν g ε : ℝ) :
    Continuous (fun x : Phase n M => weight ν g ε x.1 x.2) := by
  unfold weight hamiltonian potential
  fun_prop

private theorem gaussian_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Field n M => ∏ i, Real.exp (-b * x i ^ 2)) :=
  Integrable.fintype_prod (μ := fun _ => volume) (fun _ => integrable_exp_neg_mul_sq hb)

theorem weight_integrable {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε) :
    Integrable (fun x : Phase n M => weight ν g ε x.1 x.2) := by
  have hq := gaussian_integrable (n:=n) (M:=M) (b:=ν^2/2) (by positivity)
  have hp := gaussian_integrable (n:=n) (M:=M) (b:=1/2) (by norm_num)
  apply (hq.mul_prod hp).mono' (weight_continuous ν g ε).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [weight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  change Real.exp _ ≤ (∏ i, Real.exp (-(ν^2/2) * x.1 i ^ 2)) *
    ∏ i, Real.exp (-(1/2 : ℝ) * x.2 i ^ 2)
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
  unfold hamiltonian potential
  simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
  have hsum (a : ℝ) (v : Field n M) :
      (∑ i, a/2 * v i ^ 2) = ∑ i, a * v i ^ 2 / 2 := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, hsum]
  simp only [one_mul]
  have hquart : 0 ≤ ∑ s : Site n M, ε * x.1 s ^ 4 / 4 := by positivity
  have hbond : 0 ≤ g/2 * ((∑ j : Fin n, ∑ a : Face M, bondW j*(x.1 (j.succ,a) - x.1 (j.castSucc,a))^2) +
      ∑ s : Site n M, ((x.1 (s.1,shiftY s.2) - x.1 s)^2 +
        (x.1 (s.1,shiftZ s.2) - x.1 s)^2)) := by
    have := fun j : Fin n => bondW_nonneg j
    have : 0 ≤ ∑ j : Fin n, ∑ a : Face M, bondW j*(x.1 (j.succ,a) - x.1 (j.castSucc,a))^2 :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ => mul_nonneg (bondW_nonneg j) (sq_nonneg _)
    positivity
  simp only [Finset.sum_add_distrib] at hbond
  linarith only [hquart, hbond]

def partition (n M : ℕ) [NeZero M] [BondWeights n] (ν g ε : ℝ) : ℝ :=
  ∫ x : Phase n M, weight ν g ε x.1 x.2

theorem partition_pos {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε) :
    0 < partition n M ν g ε :=
  integral_exp_pos (weight_integrable hν hg hε)

def gibbs (n M : ℕ) [NeZero M] [BondWeights n] (ν g ε : ℝ) : Measure (Phase n M) :=
  volume.withDensity (fun x => ENNReal.ofReal (weight ν g ε x.1 x.2 / partition n M ν g ε))

theorem gibbs_probability {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε) :
    IsProbabilityMeasure (gibbs n M ν g ε) := by
  let Z := partition n M ν g ε
  have hz : 0 < Z := partition_pos hν hg hε
  have hi := (weight_integrable (n:=n) (M:=M) hν hg hε).div_const Z
  have hn (x : Phase n M) : 0 ≤ weight ν g ε x.1 x.2 / Z :=
    div_nonneg (Real.exp_pos _).le hz.le
  constructor
  rw [gibbs, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ x : Phase n M, ENNReal.ofReal (weight ν g ε x.1 x.2 / Z)) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn),
    integral_div, show (∫ x : Phase n M, weight ν g ε x.1 x.2) = Z from rfl,
    div_self hz.ne', ENNReal.ofReal_one]

end
end SlabHeat3D.Bonded
