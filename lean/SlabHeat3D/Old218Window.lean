import SlabHeat3D.Harm219Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

/-- Cut the microscopic time at D even when the actual upper endpoint
is smaller. The late part uses only the integrable new-leg decay. -/
theorem cut218 {A R D : ℝ} (ap : 0≤A) (dp : 0≤D) {f : ℝ → ℝ} (cf : Continuous f)
    (tail : ∀ t ∈ Icc (0:ℝ) R,f t≤A*markDecay t) :
    (∫ t in Icc (0:ℝ) R,f t)≤
      (∫ t in Ioc (0:ℝ) D,(Ioc (0:ℝ) R).indicator f t)+13*A*delay193 D := by
  let S := Ioc (0:ℝ) D ∩ Ioc 0 R
  have eq : Ioc (0:ℝ) R=S ∪ Ioc D R := by
    ext t
    change (0<t ∧ t≤R) ↔ ((0<t ∧ t≤D) ∧ 0<t ∧ t≤R) ∨ (D<t ∧ t≤R)
    constructor
    · intro h
      exact (le_or_gt t D).imp (fun e => ⟨⟨h.1,e⟩,h⟩) (fun e => ⟨e,h.2⟩)
    · rintro (h|h)
      · exact h.2
      · exact ⟨dp.trans_lt h.1,h.2⟩
  have dis : Disjoint S (Ioc D R) := disjoint_left.mpr fun _ a b => not_lt_of_ge a.1.2 b.1
  have i : IntegrableOn f S := cf.integrableOn_Ioc.mono_set inter_subset_right
  have j : IntegrableOn markDecay (Ioc D R) :=
    ((mark_decay_cont R).integrableOn_compact isCompact_Icc).mono_set
      (fun _ ht => ⟨dp.trans ht.1.le,ht.2⟩)
  rw [setIntegral_indicator measurableSet_Ioc,integral_Icc_eq_integral_Ioc]
  conv_lhs => rw [eq]
  rw [setIntegral_union dis measurableSet_Ioc i cf.integrableOn_Ioc]
  apply add_le_add le_rfl
  refine (setIntegral_mono_on cf.integrableOn_Ioc (j.const_mul A) measurableSet_Ioc
    (fun t ht => tail t ⟨dp.trans ht.1.le,ht.2⟩)).trans ?_
  rw [integral_const_mul,mul_comm 13 A,mul_assoc]
  exact mul_le_mul_of_nonneg_left (return_mark_tail dp) ap

/-- Uniformity in r, frequency, offsets and labels. For each n one
may pick a different offending continuous integrand and endpoint.
The finite-distance constant need only exist at each fixed time. -/
theorem uniform_cut218 {A D : ℝ} (ap : 0≤A) (dp : 0≤D)
    (K : ℝ → ℝ → ℝ) (kp : ∀ t δ,0≤K t δ) {η : ℝ} (hp : 0<η) :
    ∀ᶠ n : ℕ in atTop,∀ (R : ℝ) (f : ℝ → ℝ),Continuous f →
      (∀ t ∈ Icc (0:ℝ) R,0≤f t ∧ f t≤A*markDecay t ∧
        ∀ δ : ℝ,0<δ → f t≤K t δ*(1/Real.sqrt n)+δ*D) →
      (∫ t in Icc (0:ℝ) R,f t)≤η := by
  classical
  let ok := fun (n : ℕ) (R : ℝ) (f : ℝ → ℝ) => Continuous f ∧
    (∀ t ∈ Icc (0:ℝ) R,0≤f t ∧ f t≤A*markDecay t ∧
      ∀ δ : ℝ,0<δ → f t≤K t δ*(1/Real.sqrt n)+δ*D)
  have pick (n : ℕ) : ∃ R f,ok n R f ∧
      ((∫ t in Icc (0:ℝ) R,f t)≤η → ∀ S g,ok n S g → (∫ t in Icc (0:ℝ) S,g t)≤η) := by
    by_cases b : ∀ S g,ok n S g → (∫ t in Icc (0:ℝ) S,g t)≤η
    · exact ⟨-1,fun _ => 0,⟨continuous_const,fun t ht => by linarith [ht.1,ht.2]⟩,fun _ => b⟩
    push Not at b
    obtain ⟨S,g,h,v⟩ := b
    exact ⟨S,g,h,fun q => False.elim (not_lt_of_ge q v)⟩
  choose R f q usePick using pick
  let F := fun n => (Ioc (0:ℝ) (R n)).indicator (f n)
  have bound (n : ℕ) (t : ℝ) (ht : 0≤t) : 0≤F n t ∧ F n t≤A*markDecay t ∧
      ∀ δ : ℝ,0<δ → F n t≤K t δ*(1/Real.sqrt n)+δ*D := by
    unfold F
    by_cases v : t ∈ Ioc (0:ℝ) (R n)
    · rw [indicator_of_mem v]
      exact (q n).2 t ⟨ht,v.2⟩
    rw [indicator_of_notMem v]
    exact ⟨le_rfl,mul_nonneg ap (mark_decay_pos ht).le,fun δ h =>
      add_nonneg (mul_nonneg (kp t δ) (by positivity)) (mul_nonneg h.le dp)⟩
  obtain ⟨T,tp,late⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((show Tendsto (fun t => 13*A*delay193 t) atTop (𝓝 0) by
      simpa using delay193_atTop.const_mul (13*A)).eventually_lt_const (half_pos hp))).exists
  have z := tendsto_integral_of_dominated_convergence
    (μ:=volume.restrict (Ioc (0:ℝ) T)) (F:=F) (f:=fun _ => (0:ℝ)) (fun t => A*markDecay t)
    (fun n => ((q n).1.aestronglyMeasurable.indicator measurableSet_Ioc))
    (((mark_decay_cont T).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self |>.const_mul A)
    (by
      intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs,abs_of_nonneg (bound n t ht.1.le).1]
      exact (bound n t ht.1.le).2.1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact vanish192 (B:=1) dp (Eventually.of_forall fun n => (bound n t ht.1.le).1)
        (fun δ h => ⟨K t δ,Eventually.of_forall fun n => (bound n t ht.1.le).2.2 δ h⟩))
  simp only [integral_zero] at z
  filter_upwards [z.eventually_lt_const (half_pos hp)] with n short
  intro S g c b
  refine usePick n ((cut218 ap tp (q n).1 (fun t h => ((q n).2 t h).2.1)).trans ?_) S g ⟨c,b⟩
  exact (add_lt_add short late).le.trans (by linarith)

end
end SlabHeat3D.EulerSum
