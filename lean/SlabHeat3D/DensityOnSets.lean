import SlabHeat3D.DensityIntervals
namespace SlabHeat3D
open MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
variable {T u : ℝ}

theorem density_on_sets {n : ℕ}
    {j : ℝ → ℂ} (cj : Continuous j) {C e : ℝ} (cp : 0≤C)
    (short : (∫ t in Icc 0 u,‖j t‖)≤e)
    (long : (∫ t in Icc u T,‖j t‖^2)≤C^2/n)
    {E : Set ℝ} (ms : MeasurableSet E) (sub : E ⊆ Icc 0 T) :
    (∫ t in E,‖j t‖)≤e+C*Real.sqrt (volume.real E/n) := by
  let s := E ∩ Ico 0 u
  let r := E ∩ Icc u T
  have a : s ⊆ Icc 0 u := inter_subset_right.trans Ico_subset_Icc_self
  have b : r ⊆ Icc u T := inter_subset_right
  have eq : E=s ∪ r := by
    ext t
    have h := @sub t
    simp only [s,r,mem_union,mem_inter_iff,mem_Ico,mem_Icc] at *
    grind
  have dis : Disjoint s r := disjoint_left.mpr fun _ h k => not_lt.mpr k.2.1 h.2.2
  have i := cj.norm.continuousOn.integrableOn_compact
    (isCompact_Icc (a:=(0:ℝ)) (b:=u)) (μ:=volume)
  have d := cj.norm.continuousOn.integrableOn_compact
    (isCompact_Icc (a:=u) (b:=T)) (μ:=volume)
  rw [eq,setIntegral_union dis (ms.inter measurableSet_Icc) (i.mono_set a) (d.mono_set b)]
  apply add_le_add
  · exact (setIntegral_mono_set i (ae_of_all _ fun _ => norm_nonneg _)
      (ae_of_all _ fun _ h => a h)).trans short
  let m := (volume : Measure ℝ).restrict r
  have fin : volume E≠⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono sub) measure_Icc_lt_top)
  haveI : IsFiniteMeasure m := ⟨by
    rw [show m=(volume : Measure ℝ).restrict r from rfl,Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono b) measure_Icc_lt_top⟩
  have sqi := (cj.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_Icc (a:=u) (b:=T)) (μ:=volume)
  have f : MemLp (fun t => ‖j t‖) 2 m :=
    (memLp_two_iff_integrable_sq cj.norm.aestronglyMeasurable).mpr (sqi.mono_set b)
  have z := density_cauchy f (memLp_const (1:ℝ))
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => zero_le_one)
  simp only [mul_one,one_pow,m,integral_const,smul_eq_mul,measureReal_restrict_apply_univ] at z
  apply z.trans
  have p := (setIntegral_mono_set sqi (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ h => b h)).trans long
  apply (mul_le_mul (Real.sqrt_le_sqrt p)
    (Real.sqrt_le_sqrt (measureReal_mono (show r ⊆ E from inter_subset_left) fin))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
  rw [←eq,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq cp,Real.sqrt_div measureReal_nonneg]
  ring

end
end SlabHeat3D
