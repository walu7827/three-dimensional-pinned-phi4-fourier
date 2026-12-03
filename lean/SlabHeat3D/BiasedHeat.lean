import SlabHeat3D.BiasedMoments
import SlabHeat3D.EquilibriumHeat
/-! True finite-record heat drift and second moment in the biased microscopic slab. -/
namespace SlabHeat3D
open Set MeasureTheory ProbabilityTheory Function Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
local notation "P" => preparedLaw n M ν g ε
include hν hg hε

/-- The time-integrated mean squared stochastic heat amplitude computed in the biased trajectory. -/
def biasedHeatPowerIntegral (n M : ℕ) [NeZero M] (ν g ε d : ℝ) (T : ℝ≥0) :=
  ∫ u in (0:ℝ)..T, ∫ z, ∑ i : BathPort M, (heatWeight ν g ε d u.toNNReal i z)^2 ∂preparedLaw n M ν g ε

private theorem biased_norm_limit (d : ℝ) (T : ℝ≥0) :
    Tendsto (fun r : ℕ => ‖boundedHeatIntegral (n:=n) (M:=M) hν hg hε r T d‖^2) atTop
      (𝓝 (biasedHeatPowerIntegral n M ν g ε d T)) := by
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  let μ := biasTimeLaw n M ν g ε T
  let B := fun (r : ℕ) (w : ℝ × PreparedSample n M) => ∑ i : BathPort M, (boundedHeatWeight r ν g ε d w.1.toNNReal i w.2)^2
  let A := fun w : ℝ × PreparedSample n M => ∑ i : BathPort M, (heatWeight ν g ε d w.1.toNNReal i w.2)^2
  have hi : Integrable A μ := by
    apply integrable_finset_sum; intro i _
    simpa only [heatWeight,faceMomentum,microPath,mul_pow] using
      (biased_momentum_square_integrable hν hg hε d T (heatSite i)).const_mul ((signedHeatFactor d i)^2)
  have hx : Measurable (fun w : ℝ × PreparedSample n M => microPath ν g ε d w.2 w.1) := by
    apply measurable_uncurry_of_continuous_of_measurable (u:=fun s z => microPath ν g ε d z s)
    · intro z; exact (preparedState_continuous hν hg hε d z).comp continuous_real_toNNReal
    · intro s; exact (((preparedState_progMeasurable hν hg hε d).stronglyAdapted.adapted s.toNNReal).mono ((bathFiltration n M).le _) le_rfl)
  have hm (r) : Measurable (B r) := by
    apply Finset.measurable_sum; intro i _
    have h : Measurable (fun w : ℝ × PreparedSample n M => (microPath ν g ε d w.2 w.1).2 (heatSite i)) := (measurable_pi_apply _).comp (measurable_snd.comp hx)
    exact (measurable_const.mul (measurable_const.max (measurable_const.min h))).pow_const 2
  have hb (r) (w : ℝ × PreparedSample n M) : ‖B r w‖ ≤ A w := by
    rw [Real.norm_of_nonneg (show 0 ≤ B r w from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.sum_le_sum (fun i _ => boundedHeatWeight_sq_le ν g ε d _ _ i w.2)
  have hl : Tendsto (fun r => ∫ w, B r w ∂μ) atTop (𝓝 (∫ w, A w ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (F:=B) (f:=A) A (fun r => (hm r).aestronglyMeasurable) hi (fun r => ae_of_all _ (hb r))
    apply ae_of_all
    intro w
    obtain ⟨R,hR⟩ := boundedHeatWeight_on_record hν hg hε d w.1.toNNReal w.2
    obtain ⟨k,hk⟩ := exists_nat_ge R
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with r hr
    exact Finset.sum_congr rfl fun i _ => congrArg (fun v : ℝ => v^2)
      (hR r (hk.trans (by exact_mod_cast hr)) _ le_rfl i).symm
  have em (r : ℕ) : (∫ w, B r w ∂μ) = ‖boundedHeatIntegral (n:=n) (M:=M) hν hg hε r T d‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    rw [boundedHeatIntegral_isometry,intervalIntegral.integral_of_le T.coe_nonneg]
    exact integral_prod _ (hi.mono' (hm r).aestronglyMeasurable (ae_of_all _ (hb r)))
  have eA : (∫ w, A w ∂μ) = biasedHeatPowerIntegral n M ν g ε d T := by
    rw [biasedHeatPowerIntegral,intervalIntegral.integral_of_le T.coe_nonneg]; exact integral_prod _ hi
  rw [← eA]; exact hl.congr em

/-- Removing the heat cutoff in L² for the actual biased process. The limiting
variance is the original time-integrated port power at this bias. -/
theorem biased_heat_L2_limit (hn : 0<n) (d : ℝ) (hL : 0≤1+d/2) (hR : 0≤1-d/2) (T : ℝ≥0) :
    ∃ Y : Lp ℝ 2 P, Tendsto (fun r : ℕ => boundedHeatIntegral (n:=n) (M:=M) hν hg hε (r:ℝ≥0) T d) atTop (𝓝 Y) ∧
      (⇑Y =ᵐ[P] fun z => recordQ ν g ε T (microPath ν g ε d z)+recordS T (microPath ν g ε d z)-area M*d*(T:ℝ)/2) ∧
      ‖Y‖^2 = biasedHeatPowerIntegral n M ν g ε d T :=
  heat_limit_of_clipped_power hν hg hε T d _ _ (biased_norm_limit hν hg hε d T)
    (biased_boundedHeatIntegral_eventually_eq_record hn hν hg hε d hL hR T)

/-- The finite bias physical heat mean, at the original area with both face
temperatures nonnegative. This is the heat drift in the response computation. -/
theorem biased_physical_heat_mean (hn : 0<n) (d : ℝ) (hL : 0≤1+d/2) (hR : 0≤1-d/2) (T : ℝ≥0) :
    Integrable (fun z => recordQ ν g ε T (microPath ν g ε d z)) P ∧
    (∫ z, recordQ ν g ε T (microPath ν g ε d z) ∂P) =
      area M*d*(T:ℝ)/2 - ∫ u in (0:ℝ)..T, ∫ z, sigma (microPath ν g ε d z u).2 ∂P := by
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  let Q := fun z : PreparedSample n M => recordQ ν g ε T (microPath ν g ε d z)
  let S := fun z : PreparedSample n M => recordS T (microPath ν g ε d z)
  let C := area M*d*(T:ℝ)/2
  obtain ⟨Y,hy,he,_⟩ := biased_heat_L2_limit (M:=M) hν hg hε hn d hL hR T
  have hY : Integrable (fun z => Q z+S z-C) P := ((Lp.memLp Y).integrable (by norm_num)).congr he
  obtain ⟨hs,hs'⟩ := biased_integrated_source_mean (n:=n) (M:=M) hν hg hε d T
  change Integrable S P at hs
  have hQ : Integrable Q P := by
    apply ((hY.add (integrable_const C)).sub hs).congr
    filter_upwards with z; change (Q z+S z-C+C)-S z=Q z; ring
  refine ⟨hQ,?_⟩
  have h0 := mean_of_heat_limit hν hg hε T d hy he
  change (∫ z, Q z+S z-C ∂P)=0 at h0
  have hQS : Integrable (fun z => Q z+S z) P := hQ.add hs
  rw [integral_sub hQS (integrable_const C),integral_add hQ hs] at h0
  simp only [integral_const,probReal_univ,one_smul] at h0
  rw [←hs']; change (∫ z, Q z ∂P)= C-∫ z, S z ∂P
  linarith
end
end SlabHeat3D
