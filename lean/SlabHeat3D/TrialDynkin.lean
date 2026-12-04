import SlabHeat3D.StationaryTrialPair

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε

/-- The weak generator pairing holds at every nonnegative microscopic
time on the real equilibrium trajectory, for one fixed initial weight. -/
theorem physical_micro_pair_right_derivative (hn : 0<n) {a f : Phase n M → ℝ}
    (hm : Measurable a) (ha : MemLp a 2 G) (hf : HasTemperateGrowth f) {s : ℝ} (hs : 0≤s) :
    HasDerivWithinAt (microPair ν g ε a f) (microPair ν g ε a (generator ν g ε 0 f) s) (Ioi s) s := by
  let T : ℝ≥0 := ⟨s,hs⟩
  let A := fun z : PreparedSample n M => a z.1
  let X := preparedState (n:=n) (M:=M) ν g ε 0 T
  let L := generator ν g ε 0 f
  have hl := physical_trial_generator_temperate ν g ε 0 hf
  have hf2 := physical_trial_L2 hν hg hε hf
  have hl2 := physical_trial_L2 hν hg hε hl
  have haP : MemLp A 2 P := ha.comp_measurePreserving measurePreserving_fst
  have hma : Measurable[bathFiltration n M T] A := by
    have a0 := ((preparedState_progMeasurable (n:=n) (M:=M) hν hg hε 0).stronglyAdapted.adapted 0).mono
      ((bathFiltration n M).mono (show (0:ℝ≥0)≤T from zero_le _)) le_rfl
    have hh := hm.comp a0
    simpa only [A,Function.comp_def,preparedState_zero hν hg hε] using hh
  obtain ⟨H,mH,hH,restart⟩ := physical_weighted_restart hν hg hε hn T hma haP
  have es : microPair ν g ε a L s=∫ x,H x*L x ∂G := by
    have he := restart (fun z => L z.1) (hl.1.continuous.measurable.comp measurable_fst)
      (hl2.comp_measurePreserving measurePreserving_fst)
    have ht : s.toNNReal=T := Real.toNNReal_of_nonneg _
    change (∫ z,A z*L (microPath ν g ε 0 z s) ∂P)=_
    simp only [microPath,ht]; exact he.trans (prepared_initial_law.integral_comp
      (f:=fun x => H x*L x) (mH.mul hl.1.continuous.measurable).aestronglyMeasurable)
  have h := physical_weighted_generator_limit hν hg hε hf mH hH (d:=0) (by norm_num)
  change Tendsto _ _ (𝓝 (∫ x,H x*L x ∂G)) at h
  rw [←es] at h
  have shift : Tendsto (fun r : ℝ => r-s) (𝓝[>] s) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr; refine ⟨?_,?_⟩
    · simpa using ((continuous_id.sub (continuous_const (y:=s))).continuousAt (x:=s)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi s))
    · filter_upwards [self_mem_nhdsWithin] with r hr using (show 0<r-s from sub_pos.mpr (show s<r from hr))
  apply (hasDerivWithinAt_iff_tendsto_slope' (show s ∉ Ioi s by simp)).mpr
  apply (h.comp shift).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : s<r := hr
  let u : ℝ≥0 := ⟨r-s,(sub_pos.mpr hr').le⟩
  let F := fun z : PreparedSample n M => (f (microPath ν g ε 0 z (r-s))-f z.1)/(r-s)
  have h2 (v : ℝ) : MemLp (fun z => f (microPath ν g ε 0 z v)) 2 P :=
    hf2.comp_measurePreserving (equilibrium_state_measurePreserving hν hg hε hn v.toNNReal)
  have i0 := haP.integrable_mul (h2 s)
  have i1 := haP.integrable_mul (h2 r)
  have mq : Measurable F := ((hf.1.continuous.measurable.comp (microPath_measurable_at hν hg hε 0 _)).sub
    (hf.1.continuous.measurable.comp measurable_fst)).div_const _
  have hF : MemLp F 2 P := by
    have hh := ((h2 (r-s)).sub (hf2.comp_measurePreserving measurePreserving_fst)).const_mul (r-s)⁻¹
    apply (memLp_congr_ae (g:=F) _).mp hh
    exact ae_of_all _ (fun z => by dsimp [F]; rw [div_eq_inv_mul])
  have he := (restart F mq hF).symm
  apply he.trans
  have heq : (∫ z,A z*F (X z,futureBath T z) ∂P) =
      ∫ z, (A z*f (microPath ν g ε 0 z r)-A z*f (microPath ν g ε 0 z s))/(r-s) ∂P := by
    apply integral_congr_ae
    filter_upwards [physical_path_restart hν hg hε T 0] with z hz
    have e1 : ((T+u:ℝ≥0):ℝ)=r := by change s+(r-s)=r; ring
    have e2 : r.toNNReal=T+u := by rw [←e1,Real.toNNReal_coe]
    have e3 : s.toNNReal=T := Real.toNNReal_of_nonneg _
    have e4 : (r-s).toNNReal=u := Real.toNNReal_of_nonneg _
    simp only [F,microPath,e2,e3,e4,X,←hz u]; ring
  rw [heq,integral_div,integral_sub (f:=fun z => A z*f (microPath ν g ε 0 z r))
    (g:=fun z => A z*f (microPath ν g ε 0 z s)) i1 i0,slope_def_field]
  rfl

/-- Integrated generator identity without an assumed semigroup domain. -/
theorem physical_micro_pair_dynkin (hn : 0<n) {a f : Phase n M → ℝ}
    (hm : Measurable a) (ha : MemLp a 2 G) (hf : HasTemperateGrowth f) {T : ℝ} (hT : 0≤T) :
    microPair ν g ε a f T-(∫ x,a x*f x ∂G)=∫ r in (0:ℝ)..T,microPair ν g ε a (generator ν g ε 0 f) r := by
  have hL := physical_trial_generator_temperate ν g ε 0 hf
  have hc := physical_micro_pair_continuous hν hg hε hn ha hf.1.continuous (physical_trial_L2 hν hg hε hf)
  have hcl := physical_micro_pair_continuous hν hg hε hn ha hL.1.continuous (physical_trial_L2 hν hg hε hL)
  rw [←physical_micro_pair_zero hν hg hε hm hf.1.continuous.measurable]
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hc.continuousOn
    (fun _ ht => physical_micro_pair_right_derivative hν hg hε hn hm ha hf ht.1.le) (hcl.intervalIntegrable ..)).symm

end
end SlabHeat3D
