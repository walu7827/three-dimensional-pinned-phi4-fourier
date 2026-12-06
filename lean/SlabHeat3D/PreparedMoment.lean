import SlabHeat3D.Energy

namespace SlabHeat3D
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {n M : ℕ} [NeZero M]

theorem energy_coercive (ν : ℝ) {g ε : ℝ} (hg : 0 ≤ g) (hε : 0 ≤ ε) (x : Phase n M) :
    (∑ s, x.2 s ^ 2 / 2) + (∑ s, ν^2 * x.1 s ^ 2 / 2) ≤ energy ν g ε x := by
  unfold energy hamiltonian potential
  rw [Finset.sum_add_distrib]
  have h4 : 0 ≤ ∑ s : Site n M, ε * x.1 s ^ 4 / 4 := by positivity
  have hb : 0 ≤ g/2 * ((∑ j : Fin n, ∑ a : Face M, (x.1 (j.succ,a) - x.1 (j.castSucc,a))^2) +
      ∑ s : Site n M, ((x.1 (s.1,shiftY s.2) - x.1 s)^2 +
        (x.1 (s.1,shiftZ s.2) - x.1 s)^2)) := by positivity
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

theorem gibbs_exp_energy_integrable {ν g ε θ : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
    (hθ : θ < 1) : Integrable (fun x : Phase n M => Real.exp (θ * energy ν g ε x))
      (gibbs n M ν g ε) := by
  let Z := partition n M ν g ε
  have hz : 0 < Z := partition_pos hν hg hε
  have hc := (weight_continuous (n:=n) (M:=M) ν g ε).div_const Z
  rw [gibbs, integrable_withDensity_iff_integrable_smul' hc.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply ((boltzmann_integrable (n:=n) (M:=M) hν hg hε (β:=1-θ) (by linarith)).div_const Z).congr
  filter_upwards with x
  have hn : 0 ≤ weight ν g ε x.1 x.2 / Z := div_nonneg (Real.exp_pos _).le hz.le
  rw [ENNReal.toReal_ofReal hn, smul_eq_mul]
  change Real.exp (-(1-θ) * energy ν g ε x) / Z =
    Real.exp (-energy ν g ε x) / Z * Real.exp (θ * energy ν g ε x)
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  ring

theorem prepared_energy_tail {ν g ε θ : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
    (hθ₀ : 0 < θ) (hθ : θ < 1) (R : ℝ) :
    Real.exp (θ * R) * (gibbs n M ν g ε).real {x | R ≤ energy ν g ε x} ≤
      ∫ x, Real.exp (θ * energy ν g ε x) ∂gibbs n M ν g ε := by
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun _ => (Real.exp_pos _).le))
    (gibbs_exp_energy_integrable (n:=n) (M:=M) hν hg hε hθ) (Real.exp (θ * R))
  simpa only [Real.exp_le_exp, mul_le_mul_iff_right₀ hθ₀] using h

end
end SlabHeat3D
