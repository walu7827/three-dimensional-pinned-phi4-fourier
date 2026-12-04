import SlabHeat3D.ThermalRestart
import SlabHeat3D.ThermalDifference
import SlabHeat3D.SourceCorrelation

/-! Propagate the first-window change of the actual prepared law to each
later time on a physical grid. No short-window asymptotic is assumed. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε

/-- The true instantaneous polynomial source is integrable at every fixed time
for all temperature biases in a neighborhood of equilibrium. -/
theorem biased_endpoint_source_integrable (hn : 0<n) {d : ℝ} (hd : |d|≤1) (t : ℝ≥0) :
    Integrable (fun z => sigma (preparedState ν g ε d t z).2) P := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  have hm := sigma_phase_continuous.measurable.comp
    (((preparedState_progMeasurable (n:=n) (M:=M) hν hg hε d).stronglyAdapted.adapted t).mono
      ((bathFiltration n M).le _) le_rfl)
  have hi := ((equilibrium_source_memLp (n:=n) (M:=M) hν hg hε hn (t:ℝ)).integrable (by norm_num)).abs
  obtain ⟨B,hB,hB0,hbd⟩ := physical_sigma_temperature_lipschitz (n:=n) (M:=M) hν hg hε t
  apply (hi.add hB).mono' hm.aestronglyMeasurable
  filter_upwards with z
  have hb := hbd z d 0 hd (by norm_num) t ⟨t.coe_nonneg,le_rfl⟩
  simp only [microPath,Real.toNNReal_coe,sub_zero] at hb
  change |sigma (preparedState ν g ε d t z).2| ≤ |equilibriumSourceAt ν g ε t z| + B z
  simp only [equilibriumSourceAt,microPath,Real.toNNReal_coe]
  linarith [abs_sub_abs_le_abs_sub (sigma (preparedState ν g ε d t z).2) (sigma (preparedState ν g ε 0 t z).2), mul_le_of_le_one_right (hB0 z) hd]

/-- The finite-bias evolution of the original surface source is the sum of
the first-window law changes tested against its actual later transitions. -/
theorem biased_source_grid_difference (hn : 0<n) {d : ℝ} (hd : |d|≤1) (h : ℝ≥0) (N : ℕ) :
    let X := preparedState (n:=n) (M:=M) ν g ε d
    let F := fun (j : ℕ) (x : Phase n M) => ∫ w, sigma (X (j • h) (x,w)).2 ∂bathLaw M
    (∫ z, sigma (X (N • h) z).2 ∂P) - (∫ z, sigma (X 0 z).2 ∂P) =
      ∑ j ∈ Finset.range N, ((∫ x,F j x ∂(P).map (X h)) - ∫ x,F j x ∂gibbs n M ν g ε) := by
  let X := preparedState (n:=n) (M:=M) ν g ε d
  let H := fun j : ℕ => ∫ z,sigma (X (j • h) z).2 ∂P
  let F := fun (j : ℕ) (x : Phase n M) => ∫ w, sigma (X (j • h) (x,w)).2 ∂bathLaw M
  have step (j : ℕ) : H (j+1)-H j = (∫ x,F j x ∂(P).map (X h)) - ∫ x,F j x ∂gibbs n M ν g ε := by
    have he := physical_mean_window_difference (n:=n) (M:=M) hν hg hε h (j • h) d (fun x : Phase n M => sigma x.2) sigma_phase_continuous.measurable
      (biased_endpoint_source_integrable hν hg hε hn hd _) (biased_endpoint_source_integrable hν hg hε hn hd _)
    simpa only [H,X,F,succ_nsmul',Nat.succ_eq_add_one] using he
  change _ = ∑ j ∈ Finset.range N, ((∫ x,F j x ∂(P).map (X h))-∫ x,F j x ∂gibbs n M ν g ε)
  simp_rw [←step]
  rw [Finset.sum_range_sub]
  simp [H,X]

end
end SlabHeat3D
