import SlabHeat3D.GradientNoise
namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "Ω" => GradientNoise n M
local notation "P" => gradientNoiseLaw n M

open MeasurableSpace TopologicalSpace
private abbrev Raw := ℝ≥0 → ℝ
private def before (s : ℝ≥0) (z : Raw) (t : Set.Iic s) := brownian t z
private def after (s : ℝ≥0) (z : Raw) (t : ℝ≥0) := brownian (s+t) z-brownian s z

def gradientFuture (s : ℝ≥0) (w : Ω) : Ω := fun i => after s (w i)
private def history (s : ℝ≥0) (w : Ω) := fun i => before s (w i)

private theorem single_split (s : ℝ≥0) :
    MeasurePreserving (fun z => (before s z,after s z)) gaussianLimit
      ((gaussianLimit.map (before s)).prod gaussianLimit) := by
  have a : Measurable (before s) := measurable_pi_lambda _ fun _ => measurable_brownian _
  have b : Measurable (after s) := measurable_pi_lambda _ fun _ =>
    (measurable_brownian _).sub (measurable_brownian _)
  have hi : IndepFun (before s) (after s) gaussianLimit :=
    (IsPreBrownian.indepFun_shift («P»:=gaussianLimit) measurable_brownian s).symm
  letI : IsPreBrownian (fun t w => after s w t) gaussianLimit :=
    IsPreBrownian.shift (X:=brownian) («P»:=gaussianLimit) s
  have l : HasLaw (after s) gaussianLimit gaussianLimit :=
    IsPreBrownian.hasLaw_gaussianLimit (X:=fun t w => after s w t) b.aemeasurable
  refine ⟨a.prodMk b,?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map a.aemeasurable b.aemeasurable).mp hi,l.map_eq]

private theorem all_split (s : ℝ≥0) :
    MeasurePreserving (fun w : Ω => (history s w,gradientFuture s w)) P
      ((Measure.pi fun _ : Bool × I => gaussianLimit.map (before s)).prod P) := by
  have a : Measurable (before s) := measurable_pi_lambda _ fun _ => measurable_brownian _
  letI : IsProbabilityMeasure (gaussianLimit.map (before s)) :=
    Measure.isProbabilityMeasure_map a.aemeasurable
  let f := fun w : Ω => fun i => (before s (w i),after s (w i))
  have hp : MeasurePreserving f P
      (Measure.pi fun _ : Bool × I => (gaussianLimit.map (before s)).prod gaussianLimit) := by
    refine ⟨measurable_pi_lambda _ (fun i => (single_split s).measurable.comp
      (measurable_pi_apply i)),?_⟩
    change (Measure.pi (fun _ : Bool × I => gaussianLimit)).map
      (fun w i => (fun z => (before s z,after s z)) (w i))=_
    rw [Measure.pi_map_pi (fun _ => (single_split s).measurable.aemeasurable),
      (single_split s).map_eq]
  exact (measurePreserving_arrowProdEquivProdArrow (Set.Iic s → ℝ) Raw (Bool × I)
    (fun _ => gaussianLimit.map (before s)) (fun _ => gaussianLimit)).comp hp

private theorem past_record (s : ℝ≥0) :
    Measurable[MeasurableSpace.comap (history (n:=n) (M:=M) s) inferInstance]
      (gradientNoiseRecord s) := by
  letI : MeasurableSpace Ω := MeasurableSpace.comap (history (n:=n) (M:=M) s) inferInstance
  apply (ProbabilityTheory.ContinuousMap.measurable_iff_eval _).mpr
  intro t
  let r : Set.Iic s := ⟨(t:ℝ).toNNReal,Real.toNNReal_le_iff_le_coe.mpr t.property.2⟩
  let f := fun u : Bool × I → Set.Iic s → ℝ =>
    ((fun i => Real.sqrt 2*u (false,i) r),fun i => Real.sqrt 2*u (true,i) r)
  have mf : Measurable f := by unfold f; fun_prop
  exact mf.comp (comap_measurable (history s))

/-- Restart at deterministic s. The whole future noise is independent
of the continuous record used to compute the state at s. -/
theorem gradient_noise_split (s : ℝ≥0) :
    MeasurePreserving (fun w => (gradientNoiseRecord s w,gradientFuture s w)) P
      (((P).map (gradientNoiseRecord s)).prod P) := by
  have a : Measurable (before s) := measurable_pi_lambda _ fun _ => measurable_brownian _
  letI : IsProbabilityMeasure (gaussianLimit.map (before s)) :=
    Measure.isProbabilityMeasure_map a.aemeasurable
  have d := all_split (n:=n) (M:=M) s
  have hp := measurePreserving_fst.comp d
  have hf := measurePreserving_snd.comp d
  have hi : IndepFun (history s) (gradientFuture s) P := by
    apply (indepFun_iff_map_prod_eq_prod_map_map hp.measurable.aemeasurable
      hf.measurable.aemeasurable).mpr
    exact d.map_eq.trans (congrArg₂ Measure.prod hp.map_eq.symm hf.map_eq.symm)
  have he : IndepFun (gradientNoiseRecord s) (gradientFuture s) P :=
    (IndepFun_iff_Indep ..).mpr (indep_of_indep_of_le_left ((IndepFun_iff_Indep ..).mp hi)
      (past_record s).comap_le)
  have m := gradient_noise_measurable (n:=n) (M:=M) s
  refine ⟨m.prodMk hf.measurable,?_⟩
  exact ((indepFun_iff_map_prod_eq_prod_map_map m.aemeasurable hf.measurable.aemeasurable).mp he).trans
    (congrArg (Measure.prod _) hf.map_eq)

theorem gradient_future_law (s : ℝ≥0) : MeasurePreserving (gradientFuture s) P P := by
  letI := Measure.isProbabilityMeasure_map
    (μ:=P) (gradient_noise_measurable (n:=n) (M:=M) s).aemeasurable
  exact measurePreserving_snd.comp (gradient_noise_split s)

theorem gradient_future_realized (s : ℝ≥0) :
    ∀ᵐ w ∂P,∀ i t,gradientBrownian i (gradientFuture s w) t=gradientFuture s w i t := by
  have he (i : Bool × I) (t : ℝ≥0) :
      ∀ᵐ w ∂P,gradientBrownian i (gradientFuture s w) t=gradientFuture s w i t := by
    have hl := ((measurePreserving_eval (fun _ => gaussianLimit) i).comp
      (gradient_future_law s)).hasLaw
    exact (hl.ae_iff (p:=fun w => brownian t w=w t)
      (measurableSet_setOf.mp (measurableSet_eq_fun (measurable_brownian t)
        (measurable_pi_apply t)))).2 (brownian_ae_eq_preBrownian t)
  have hcount := ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => he i (denseSeq ℝ≥0 j)))
  filter_upwards [hcount] with w hw
  intro i
  have hc : Continuous (gradientFuture s w i) :=
    ((continuous_brownian (w i)).comp (continuous_const.add continuous_id)).sub continuous_const
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer (continuous_brownian _) hc (funext (hw i)))

end
end SlabHeat3D
