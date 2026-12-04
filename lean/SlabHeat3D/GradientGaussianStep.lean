import SlabHeat3D.GradientDriftAverage
namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Conf" => Field n M
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "Ω" => GradientNoise n M
local notation "P" => gradientNoiseLaw n M
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "ρ" => staticLaw ν g ε c h
local notation "Y" => gradientState ν g ε c h
local notation "V" => gradientTranslation

abbrev GradientVector (n M : ℕ) := Bool × Site n M → ℝ

def gradientNormals (n M : ℕ) [NeZero M] : Measure (GradientVector n M) := Measure.pi (fun _ : Bool × Site n M => gaussianReal 0 1)

def gradientVectorPhase (a : GradientVector n M) : Ph :=
  ((fun i => a (false,i)),fun i => a (true,i))

omit [NeZero M] in
theorem measurable_gradient_vector : Measurable (gradientVectorPhase (n:=n) (M:=M)) :=
  (measurable_pi_lambda _ fun i => measurable_pi_apply (false,i)).prodMk
    (measurable_pi_lambda _ fun i => measurable_pi_apply (true,i))

/-- The elementary heat step for the full Laplacian. Its integration
variables have a single law for all step sizes, including zero. -/
def gaussianCorrelation (ν g ε : ℝ) (c : Conf) (h : ℝ) (f l : Ph → ℝ)
    (t : ℝ≥0) (s : ℝ) :=
  ∫ z,f (gradientState ν g ε c h t
    (z.1.1+Real.sqrt (2*s) • gradientVectorPhase z.1.2) z.2)*l z.1.1
      ∂(((staticLaw ν g ε c h).prod (gradientNormals n M)).prod P)

theorem gradient_increment_law (s : ℝ≥0) :
    MeasurePreserving (fun w : Ω => fun i => gradientFuture 0 w i s) P
      (Measure.pi fun _ : Bool × I => gaussianReal 0 s) :=
  (measurePreserving_pi (fun _ : Bool × I => gaussianLimit) (fun _ => gaussianReal 0 s)
    (fun _ => ⟨measurable_pi_apply s,hasLaw_eval_gaussianLimit.map_eq⟩)).comp
    (gradient_future_law 0)

theorem gradient_scaled_law (s : ℝ≥0) :
    MeasurePreserving (fun a : GradientVector n M => fun i => Real.sqrt s*a i)
      (gradientNormals n M) (Measure.pi fun _ : Bool × I => gaussianReal 0 s) := by
  have d := gaussianReal_const_mul (MeasurePreserving.id (gaussianReal 0 1)).hasLaw (Real.sqrt s)
  have e : (⟨Real.sqrt s^2,sq_nonneg _⟩ : ℝ≥0)=s := NNReal.eq (Real.sq_sqrt s.coe_nonneg)
  rw [mul_zero,e,mul_one] at d
  exact measurePreserving_pi _ _ (fun _ => ⟨measurable_const.mul measurable_id,d.map_eq⟩)

instance gradient_normals_probability : IsProbabilityMeasure (gradientNormals n M) := by
  unfold gradientNormals
  infer_instance

include hν hg he hc hh
theorem translated_eq_gaussian {f l : Ph → ℝ} (hf : TG f) (hl : TG l)
    (t : ℝ≥0) {s : ℝ} (hs : 0≤s) :
    translatedCorrelation ν g ε c h f l t s=gaussianCorrelation ν g ε c h f l t s := by
  letI := static_probability hν hg he c hc hh
  let F := fun z : (Ph × GradientVector n M) × Ω =>
    f (Y t (z.1.1+Real.sqrt 2 • gradientVectorPhase z.1.2) z.2)*l z.1.1
  have m : Measurable F := (hf.1.continuous.measurable.comp
    ((measurable_gradient_state hg he c hc hh t).comp
      (((measurable_fst.comp measurable_fst).add (measurable_const.smul
        (measurable_gradient_vector.comp (measurable_snd.comp measurable_fst)))).prodMk
        measurable_snd))).mul (hl.1.continuous.measurable.comp (measurable_fst.comp measurable_fst))
  have a := ((MeasurePreserving.id ρ).prod
    (gradient_increment_law (n:=n) (M:=M) s.toNNReal)).prod (MeasurePreserving.id P)
  letI : SFinite (gradientNormals n M) :=
    inferInstanceAs (SFinite (Measure.pi fun _ : Bool × I => gaussianReal 0 1))
  have scale := gradient_scaled_law (n:=n) (M:=M) s.toNNReal
  have ds := (MeasurePreserving.id ρ).prod scale
  have d := ds.prod (MeasurePreserving.id P)
  refine Eq.trans ?_ ((a.hasLaw.integral_comp m.aestronglyMeasurable).trans
    ((d.hasLaw.integral_comp m.aestronglyMeasurable).symm.trans ?_))
  · apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    have eq : V z.1.1 z.1.2 s=z.1.1+Real.sqrt 2 •
        gradientVectorPhase (fun i => gradientFuture 0 z.1.2 i s.toNNReal) := by
      unfold gradientTranslation
      congr 1
      have inc (i : Bool × I) : gradientFuture 0 z.1.2 i s.toNNReal=
          gradientBrownian i z.1.2 s.toNNReal-gradientBrownian i z.1.2 0 := by
        change gradientBrownian i z.1.2 (0+s.toNNReal)-_=_
        rw [zero_add]
        rfl
      ext i <;> simp [gradientDrive,gradientVectorPhase,inc,mul_sub]
    change f (Y t (V z.1.1 z.1.2 s) z.2)*_=_
    rw [eq]
    rfl
  · apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    have eq : Real.sqrt 2 • gradientVectorPhase (fun i => Real.sqrt (s.toNNReal:ℝ)*z.1.2 i)=
        Real.sqrt (2*s) • gradientVectorPhase z.1.2 := by
      rw [Real.coe_toNNReal _ hs,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),SemigroupAction.mul_smul]
      rfl
    change f (Y t (z.1.1+Real.sqrt 2 • gradientVectorPhase
      (fun i => Real.sqrt (s.toNNReal:ℝ)*z.1.2 i)) z.2)*l z.1.1=_
    rw [eq]

end
end SlabHeat3D
