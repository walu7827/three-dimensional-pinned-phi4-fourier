import SlabHeat3D.Trajectory
import BrownianMotion.Gaussian.BrownianMotion

/-! A concrete probability space for Gibbs preparation and independent continuous
Brownian motions at all ports of both faces. Time in the local integral equation
is real; only nonnegative times are used there. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

abbrev BathPort (M : ℕ) := Bool × Face M
abbrev BathSample (M : ℕ) := BathPort M → (ℝ≥0 → ℝ)

def bathLaw (M : ℕ) [NeZero M] : Measure (BathSample M) :=
  Measure.pi (fun _ : BathPort M => gaussianLimit)

instance (M : ℕ) [NeZero M] : IsProbabilityMeasure (bathLaw M) := by
  unfold bathLaw
  infer_instance

def bathPath {M : ℕ} (i : BathPort M) (ω : BathSample M) (t : ℝ≥0) : ℝ :=
  brownian t (ω i)

theorem measurable_bathPath {M : ℕ} (i : BathPort M) : Measurable (bathPath i) :=
  measurable_pi_lambda _ (fun t => (measurable_brownian t).comp (measurable_pi_apply i))

variable {n M : ℕ} [NeZero M]

theorem bathPath_hasLaw (i : BathPort M) : HasLaw (bathPath i) gaussianLimit (bathLaw M) :=
  hasLaw_brownian.comp (measurePreserving_eval (fun _ : BathPort M => gaussianLimit) i).hasLaw

theorem bathPath_isBrownian (i : BathPort M) :
    IsBrownian (fun t ω => bathPath i ω t) (bathLaw M) where
  toIsPreBrownian := (bathPath_hasLaw i).isPreBrownian
  cont := ae_of_all _ (fun ω => continuous_brownian (ω i))

theorem bathPaths_independent : iIndepFun (bathPath (M:=M)) (bathLaw M) :=
  iIndepFun_pi (fun _ : BathPort M => hasLaw_brownian.aemeasurable)

def preparedLaw (n M : ℕ) [NeZero M] (ν g ε : ℝ) : Measure (Phase n M × BathSample M) :=
  (gibbs n M ν g ε).prod (bathLaw M)

section Preparation
variable {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
include hν hg hε

theorem prepared_probability : IsProbabilityMeasure (preparedLaw n M ν g ε) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  unfold preparedLaw
  infer_instance

omit hν hg hε in
theorem prepared_initial_law : HasLaw Prod.fst (gibbs n M ν g ε) (preparedLaw n M ν g ε) := by
  exact measurePreserving_fst.hasLaw

theorem prepared_noise_law :
    HasLaw (fun z : Phase n M × BathSample M => fun i => bathPath i z.2)
      (bathLaw M) (preparedLaw n M ν g ε) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  have joint : HasLaw (fun ω : BathSample M => fun i => bathPath i ω) (bathLaw M) (bathLaw M) := by
    constructor
    · exact (measurable_pi_lambda _ measurable_bathPath).aemeasurable
    · exact ((iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_bathPath i).aemeasurable)).mp
        bathPaths_independent).trans (congrArg Measure.pi (funext (fun i => (bathPath_hasLaw i).map_eq)))
  exact joint.comp measurePreserving_snd.hasLaw

theorem prepared_bathPath_law (i : BathPort M) :
    HasLaw (fun z : Phase n M × BathSample M => bathPath i z.2) gaussianLimit
      (preparedLaw n M ν g ε) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  exact (bathPath_hasLaw i).comp measurePreserving_snd.hasLaw

theorem prepared_bathPath_isBrownian (i : BathPort M) :
    IsBrownian (fun t (z : Phase n M × BathSample M) => bathPath i z.2 t)
      (preparedLaw n M ν g ε) where
  toIsPreBrownian := (prepared_bathPath_law hν hg hε i).isPreBrownian
  cont := ae_of_all _ (fun z => continuous_brownian (z.2 i))

theorem prepared_ports_independent :
    iIndepFun (fun i (z : Phase n M × BathSample M) => bathPath i z.2)
      (preparedLaw n M ν g ε) := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((measurable_bathPath i).comp measurable_snd).aemeasurable)).mpr
  exact (prepared_noise_law hν hg hε).map_eq.trans
    (congrArg Measure.pi (funext (fun i => (prepared_bathPath_law hν hg hε i).map_eq.symm)))

theorem prepared_initial_indep :
    IndepFun Prod.fst (fun z : Phase n M × BathSample M => fun i => bathPath i z.2)
      (preparedLaw n M ν g ε) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  exact indepFun_prod measurable_id (measurable_pi_lambda _ measurable_bathPath)
end Preparation

def faceRecord (ω : BathSample M) (side : Bool) (t : ℝ) (a : Face M) : ℝ :=
  bathPath (side,a) ω t.toNNReal

omit [NeZero M] in
theorem faceRecord_continuous (ω : BathSample M) (side : Bool) : Continuous (faceRecord ω side) :=
  continuous_pi (fun a => (continuous_brownian (ω (side,a))).comp (by fun_prop))

theorem prepared_sample_local_record (ν g ε d : ℝ) (z : Phase n M × BathSample M) :
    ∃ T > 0, ∃ X, IsRecord (slabDrift ν g ε)
      (fun t => bathKick d (faceRecord z.2 false t) (faceRecord z.2 true t)) z.1 T X :=
  slab_local_record ν g ε d (faceRecord_continuous z.2 false)
    (faceRecord_continuous z.2 true) z.1

end
end SlabHeat3D
