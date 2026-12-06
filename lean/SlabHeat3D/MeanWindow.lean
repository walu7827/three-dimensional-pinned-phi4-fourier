import SlabHeat3D.WindowEnvelope

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε

theorem microPath_measurable_at (d t : ℝ) :
    Measurable (fun z : PreparedSample n M => microPath ν g ε d z t) :=
  ((preparedState_progMeasurable hν hg hε d).stronglyAdapted.adapted t.toNNReal).mono ((bathFiltration n M).le _) le_rfl

theorem propagatedSource_measurable (d t : ℝ) : Measurable (propagatedSource (n:=n) (M:=M) ν g ε d t) :=
  ((sigma_phase_continuous.measurable.comp (microPath_measurable_at hν hg hε d t)).stronglyMeasurable.integral_prod_right' (ν:=bathLaw M)).measurable

/-- Split the domination of the normalized difference of two realized drift
corrections into integrable functions of the two genuine experiments. -/
theorem source_window_domination (u : ℝ≥0) {d : ℝ} (hd : |d|≤2) :
    ∃ L : PreparedSample n M → ℝ, Integrable L P ∧ (∀ z,0≤L z) ∧
    ∃ W : BathSample M → ℝ, Integrable W (bathLaw M) ∧ (∀ w,0≤W w) ∧
    ∀ z w t, t ∈ Ioc (0:ℝ) 1 →
      let F := fun x : Phase n M => sigma (microPath ν g ε d (x,w) u).2
      let D := fun e => F (microPath ν g ε e z t)-F (bathOnlyState e z t)
      |(D d-D 0)/t|≤L z*W w := by
  obtain ⟨C,k,hC,hk,W,hW,hW0,hw⟩ := conditional_source_initial_lipschitz (n:=n) (M:=M) hν hg hε u
  obtain ⟨V,hm,hV,hi,hv⟩ := short_window_energy (n:=n) (M:=M) hν hg hε (p:=4*k+1) (by linarith)
  obtain ⟨B,hB,hB0,hb⟩ := window_displacement_L2 (n:=n) (M:=M) hν hg hε
  let A := fun z => Real.exp ((2*k)*V z)
  have hmA : Measurable A := (hm.const_mul _).exp
  have hA : MemLp A 2 P := by
    apply (memLp_two_iff_integrable_sq hmA.aestronglyMeasurable).mpr
    apply hi.mono' (hmA.pow_const 2).aestronglyMeasurable; apply ae_of_all; intro z
    change ‖Real.exp ((2*k)*V z)^2‖≤Real.exp ((4*k+1)*V z)
    rw [Real.norm_of_nonneg (sq_nonneg _),←Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith only [hV z]
  refine ⟨fun z => (2*C)*(A z*B z),(hA.integrable_mul hB).const_mul _,fun z => by dsimp [A]; positivity [hB0 z],W,hW,hW0,?_⟩
  intro z w t ht
  let F := fun x : Phase n M => sigma (microPath ν g ε d (x,w) u).2
  let D := fun e => F (microPath ν g ε e z t)-F (bathOnlyState e z t)
  have hs (e : ℝ) (he : |e|≤2) : |D e|≤C*A z*(B z*t)*W w := by
    obtain ⟨hx,hy⟩ := hv z e he t ⟨ht.1.le,ht.2⟩
    have hh := hw (microPath ν g ε e z t) (bathOnlyState e z t) w d hd u ⟨u.coe_nonneg,le_rfl⟩
    apply hh.trans
    gcongr
    · exact hW0 w
    · dsimp [A]; apply Real.exp_le_exp.mpr; nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hx hy) hk]
    · exact hb z e he t ⟨ht.1.le,ht.2⟩
  change |(D d-D 0)/t|≤_
  rw [abs_div,abs_of_pos ht.1,div_le_iff₀ ht.1]
  exact (abs_sub _ _).trans ((add_le_add (hs d hd) (hs 0 (by norm_num))).trans_eq (by ring))

/-- For the actual, generally unbounded propagated heat source, the
difference of the normalized drift corrections vanishes in prepared mean. -/
theorem mean_propagated_drift_cancellation (hn : 0<n) (u : ℝ≥0) {d : ℝ} (hd : |d|≤2) :
    let f := propagatedSource (n:=n) (M:=M) ν g ε d u
    let D := fun e (z : PreparedSample n M) t => f (microPath ν g ε e z t)-f (bathOnlyState e z t)
    Tendsto (fun t => ∫ z,(D d z t-D 0 z t)/t ∂P) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let f := propagatedSource (n:=n) (M:=M) ν g ε d u
  let F := fun (x : Phase n M) (w : BathSample M) => sigma (microPath ν g ε d (x,w) u).2
  let A := fun e (z : PreparedSample n M) t w => F (microPath ν g ε e z t) w-F (bathOnlyState e z t) w
  let D := fun e (z : PreparedSample n M) t => f (microPath ν g ε e z t)-f (bathOnlyState e z t)
  obtain ⟨L,hL,hL0,W,hW,hW0,h⟩ := source_window_domination (n:=n) (M:=M) hν hg hε u hd
  obtain ⟨_,_,hx⟩ := conditional_source_bound (M:=M) hν hg hε hn u
  have hi (x : Phase n M) : Integrable (F x) (bathLaw M) := (hx x d hd u ⟨u.coe_nonneg,le_rfl⟩).1
  have ha e z t : Integrable (A e z t) (bathLaw M) := (hi _).sub (hi _)
  have he e z t : (∫ w,A e z t w ∂bathLaw M)=D e z t := integral_sub (hi _) (hi _)
  have heq z t : (∫ w,(A d z t w-A 0 z t w)/t ∂bathLaw M)=(D d z t-D 0 z t)/t := by
    rw [integral_div,integral_sub (ha d z t) (ha 0 z t),he,he]
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t h1 h2 using ⟨h1,le_of_lt h2⟩
  have hlim (z) : Tendsto (fun t => (D d z t-D 0 z t)/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h' : Tendsto (fun t => ∫ w,(A d z t w-A 0 z t w)/t ∂bathLaw M) (𝓝[>] (0:ℝ))
        (𝓝 (∫ _ : BathSample M,(0:ℝ) ∂bathLaw M)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun w => L z*W w) _ _ (hW.const_mul _) (ae_of_all _ (fun w => realized_source_drift_cancellation hν hg hε z w u hd))
      · exact Eventually.of_forall fun t => (((ha d z t).sub (ha 0 z t)).div_const t).aestronglyMeasurable
      · filter_upwards [ht] with t ht'; exact ae_of_all _ fun w => h z w t ht'
    simpa only [heq,integral_zero] using h'
  let J := ∫ w,W w ∂bathLaw M
  have hm := propagatedSource_measurable (n:=n) (M:=M) hν hg hε d u
  have hmD e t : Measurable (fun z => D e z t) := (hm.comp (microPath_measurable_at hν hg hε e t)).sub (hm.comp (bathOnlyState_measurable e t))
  have hl : Tendsto (fun t => ∫ z,(D d z t-D 0 z t)/t ∂P) (𝓝[>] (0:ℝ)) (𝓝 (∫ _ : PreparedSample n M,(0:ℝ) ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => L z*J) _ _ (hL.mul_const _) (ae_of_all _ hlim)
    · exact Eventually.of_forall fun t => (((hmD d t).sub (hmD 0 t)).div_const t).aestronglyMeasurable
    · filter_upwards [ht] with t ht'; apply ae_of_all; intro z
      rw [←heq]
      apply (norm_integral_le_of_norm_le (hW.const_mul (L z)) (ae_of_all _ (fun w => h z w t ht'))).trans_eq
      rw [integral_const_mul]
  simpa only [integral_zero] using hl

end
end SlabHeat3D
