import SlabHeat3D.Pair218Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Y" => ComplexSlots J (k+3)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
open scoped ContDiff Interval
local notation "Z" => gradeMap213 (k:=k+1) (M:=M) p a s

variable {B T : ℝ}

/-- Moving the microscopic integral through the actual R24 clock. -/
theorem clock_swap218 (hn : 0<n) (hb : 0≤B) {f : ℝ → ℝ → Y}
    (cf : Continuous (Function.uncurry f)) :
    read218 p a s B (fun r => ∫ t in Icc (0:ℝ) T,f t r)=
      ∫ t in Icc (0:ℝ) T,read218 p a s B (f t) := by
  let L := fun r => (clockFunctional (M:=M) p zero_le_one a hn B r).comp Z
  have c := (clock_functional_cont (M:=M) p zero_le_one a hn B).comp
    (((Z).continuous.comp cf).prodMk continuous_snd)
  change Continuous (fun z : ℝ × ℝ => (clockFunctional (M:=M) p zero_le_one a hn B z.2)
    (Z (f z.1 z.2))) at c
  have h : Integrable (fun z : ℝ × ℝ => L z.2 (f z.1 z.2))
      ((volume.restrict (Icc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) B))) := by
    rw [Measure.prod_restrict]
    exact (c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (Subset.refl _) Ioc_subset_Icc_self)
  simp only [read218,slabRead,Function.comp_apply,intervalIntegral.integral_of_le hb,
    ←clock_functional_eq p zero_le_one a hn]
  refine Eq.trans ?_ (integral_integral_swap (f:=fun t r => L r (f t r)) h).symm
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  have j : Integrable (fun t => f t r) (volume.restrict (Icc (0:ℝ) T)) :=
    (cf.comp (continuous_id.prodMk (continuous_const (y:=r)))).continuousOn.integrableOn_compact isCompact_Icc
  exact ((L r).integral_comp_comm j).symm

theorem clock_cont218 (hn : 0<n) (B : ℝ) {f : ℝ → ℝ → Y}
    (cf : Continuous (Function.uncurry f)) : Continuous (fun t => read218 p a s B (f t)) := by
  simp only [read218,slabRead,Function.comp_apply,←clock_functional_eq p zero_le_one a hn]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun t r => clockFunctional (M:=M) p zero_le_one a hn B r (Z (f t r)))
    (by
      have c := (clock_functional_cont (M:=M) p zero_le_one a hn B).comp
        (((Z).continuous.comp cf).prodMk continuous_snd)
      exact c) 0 B

/-- The integrable d majorant pays the tail beyond every fixed cutoff,
even though the upper endpoint grows with n. -/
theorem clock_tail218 {f : ℕ → ℝ → ℂ} {b : ℕ → ℝ} {C : ℝ} (cp : 0≤C)
    (h : ∀ᶠ n in atTop,Continuous (f n) ∧ ∀ t ∈ Icc (0:ℝ) (b n),‖f n t‖≤C*markDecay t)
    (z : ∀ t : ℝ,0<t → Tendsto (fun n => f n t) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in Icc (0:ℝ) (b n),f n t) atTop (𝓝 0) := by
  have d : Integrable markDecay (volume.restrict (Ioi (0:ℝ))) := by
    have q := ((measurePreserving_add_left volume (1:ℝ)).integrableOn_comp_preimage
      (Homeomorph.addLeft (1:ℝ)).measurableEmbedding).mpr
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(14/13:ℝ)< -1) zero_lt_one)
    rw [show (fun x : ℝ => 1+x) ⁻¹' Set.Ioi 1=Set.Ioi 0 by ext; simp] at q
    exact q
  let g := fun n => (Iic (b n)).indicator (f n)
  have lim : Tendsto (fun n => ∫ t in Ioi (0:ℝ),g n t) atTop
      (𝓝 (∫ _ in Ioi (0:ℝ),(0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (d.const_mul C) ?_
    · filter_upwards [h] with n q
      exact q.1.aestronglyMeasurable.indicator measurableSet_Iic
    · filter_upwards [h] with n q
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have tp : 0<t := ht
      by_cases v : t≤b n
      · simpa [g,v] using q.2 t ⟨tp.le,v⟩
      · simpa [g,v] using mul_nonneg cp (mark_decay_pos tp.le).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have u := (z t ht).norm
      rw [norm_zero] at u
      refine squeeze_zero_norm (fun n => ?_) u
      by_cases v : t≤b n <;> simp [g,v]
  simpa only [g,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    Set.Iic_inter_Ioi,integral_Icc_eq_integral_Ioc,integral_zero] using lim

end
end SlabHeat3D.EulerSum
