import SlabHeat3D.WindowEnvelope
import SlabHeat3D.TerminalStorageBounds

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε

/-- A square-integrable envelope for the normalized drift of an unbounded
temperate trial, uniform over the physical unit time and bias windows. -/
theorem physical_trial_drift_envelope {f : Phase n M → ℝ} (hf : HasTemperateGrowth f) :
    ∃ B : PreparedSample n M → ℝ, MemLp B 2 P ∧ (∀ z,0≤B z) ∧
      ∀ z (d : ℝ), |d|≤2 → ∀ t ∈ Ioc (0:ℝ) 1,
        |(f (microPath ν g ε d z t)-f (bathOnlyState d z t))/t|≤B z := by
  obtain ⟨C,b,hC,hb,hl⟩ := temperate_energy_lipschitz hν hg hε hf
  obtain ⟨K,hK,hd⟩ := slab_drift_energy_exponential (n:=n) (M:=M) hν hg hε
  obtain ⟨V,hm,hV,hi,hv⟩ := short_window_energy (n:=n) (M:=M) hν hg hε
    (p:=2*(b+2)) (by linarith)
  let B := fun z => (C*K)*Real.exp ((b+2)*V z)
  have hmB : Measurable B := ((hm.const_mul _).exp.const_mul _)
  have hB : MemLp B 2 P := by
    apply (memLp_two_iff_integrable_sq hmB.aestronglyMeasurable).mpr
    apply (hi.const_mul ((C*K)^2)).congr; apply ae_of_all; intro z
    dsimp only [B]; rw [mul_pow (C*K) (Real.exp _) 2,←Real.exp_nat_mul]; congr 2; push_cast; ring
  refine ⟨B,hB,fun z => by dsimp [B]; positivity,?_⟩
  intro z d hh t ht
  let X := microPath ν g ε d z
  have hw := hv z d hh t ⟨ht.1.le,ht.2⟩
  have hl' := hl (V z) (hV z) _ _ hw.1 hw.2
  let D := ∫ r in (0:ℝ)..t,slabDrift ν g ε (X r)
  have hx := (preparedState_record hν hg hε d 1 z).2 t ⟨ht.1.le,ht.2⟩
  have he : X t-bathOnlyState d z t=D := by
    change X t=z.1+D+_ at hx; rw [hx]; dsimp only [bathOnlyState]; abel
  have hD : dist (X t) (bathOnlyState d z t) ≤ K*Real.exp (2*V z)*t := by
    rw [dist_eq_norm,he]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=t)
      (f:=fun r => slabDrift ν g ε (X r)) (C:=K*Real.exp (2*V z)) (fun r hr => by
        rw [uIoc_of_le ht.1.le] at hr
        exact hd _ (hV z) _ (hv z d hh r ⟨hr.1.le,hr.2.trans ht.2⟩).1)
    simpa only [D,sub_zero,abs_of_nonneg ht.1.le] using h
  rw [abs_div,abs_of_pos ht.1,div_le_iff₀ ht.1]
  apply hl'.trans ((mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq _)
  dsimp only [B]; rw [add_mul,Real.exp_add]; ring

/-- The microscopic drift acts on any temperate polynomial trial even
after weighting by an arbitrary square-integrable observable of the
prepared experiment. No independent copy of the endpoints is used. -/
theorem physical_trial_weighted_drift {f : Phase n M → ℝ} (hf : HasTemperateGrowth f)
    {A : PreparedSample n M → ℝ} (hA : MemLp A 2 P) {d : ℝ} (hd : |d|≤2) :
    Tendsto (fun t : ℝ => ∫ z,A z*((f (microPath ν g ε d z t)-f (bathOnlyState d z t))/t) ∂P)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ z,A z*fderiv ℝ f z.1 (slabDrift ν g ε z.1) ∂P)) := by
  obtain ⟨B,hB,hB0,hb⟩ := physical_trial_drift_envelope hν hg hε hf
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖A z‖*B z) _ _
    (hA.norm.integrable_mul hB)
  · exact ae_of_all _ (fun z => (physical_first_drift_variation hν hg hε d z
      (hf.1.of_le (by simp))).const_mul (A z))
  · apply Eventually.of_forall; intro t
    exact hA.aestronglyMeasurable.mul (((hf.1.continuous.measurable.comp
      (microPath_measurable_at hν hg hε d t)).sub (hf.1.continuous.measurable.comp
      (bathOnlyState_measurable d t))).div_const t).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht1
    apply ae_of_all; intro z; rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb z d hd t ⟨ht,le_of_lt ht1⟩) (norm_nonneg _)

/-- Mean-square convergence of the full drift part of the one-step
generator difference, in the same Gibbs and reservoir experiment. -/
theorem physical_trial_drift_mean_square {f : Phase n M → ℝ} (hf : HasTemperateGrowth f)
    {d : ℝ} (hd : |d|≤2) :
    Tendsto (fun t : ℝ => ∫ z,((f (microPath ν g ε d z t)-f (bathOnlyState d z t))/t-
      fderiv ℝ f z.1 (slabDrift ν g ε z.1))^2 ∂P) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let Q := fun (t : ℝ) (z : PreparedSample n M) => (f (microPath ν g ε d z t)-f (bathOnlyState d z t))/t
  let L := fun z : PreparedSample n M => fderiv ℝ f z.1 (slabDrift ν g ε z.1)
  have lim (z) : Tendsto (fun t => Q t z) (𝓝[>] (0:ℝ)) (𝓝 (L z)) :=
    physical_first_drift_variation hν hg hε d z (hf.1.of_le (by simp))
  obtain ⟨B,hB,hB0,hb⟩ := physical_trial_drift_envelope hν hg hε hf
  have win : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht'
    exact ⟨ht,le_of_lt ht'⟩
  have bound (z) : |L z|≤B z :=
    le_of_tendsto (lim z).abs (win.mono (fun t ht => hb z d hd t ht))
  have lmeas : Measurable L := by
    exact ((hf.1.continuous_fderiv (by simp)).clm_apply (smooth_slabDrift ν g ε).continuous).measurable.comp measurable_fst
  have h : Tendsto (fun t => ∫ z,(Q t z-L z)^2 ∂P) (𝓝[>] (0:ℝ)) (𝓝 (∫ _z : PreparedSample n M,(0:ℝ) ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => 4*(B z)^2) _ _ (hB.integrable_sq.const_mul 4)
    · apply ae_of_all; intro z; simpa using ((lim z).sub_const (L z)).pow 2
    · apply Eventually.of_forall; intro t
      have hm := ((hf.1.continuous.measurable.comp (microPath_measurable_at hν hg hε d t)).sub
        (hf.1.continuous.measurable.comp (bathOnlyState_measurable d t))).div_const t
      exact ((hm.sub lmeas).pow_const 2).aestronglyMeasurable
    · filter_upwards [win] with t ht
      apply ae_of_all; intro z
      have h : |Q t z-L z|≤2*B z := (abs_sub _ _).trans ((add_le_add (hb z d hd t ht) (bound z)).trans_eq (by ring))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hh; linarith
  simpa only [integral_zero] using h

end
end SlabHeat3D
