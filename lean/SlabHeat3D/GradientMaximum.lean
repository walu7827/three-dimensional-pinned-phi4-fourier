import SlabHeat3D.GradientMoments
namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "Ω" => GradientNoise n M
local notation "P" => gradientNoiseLaw n M

/-- Read a single centered Brownian increment record. -/
def scalarNoiseRecord (T : ℝ≥0) (w : ℝ≥0 → ℝ) : C(W T,ℝ) :=
  ⟨fun s => brownian (s:ℝ).toNNReal w-brownian 0 w,
    (((continuous_brownian w).comp continuous_real_toNNReal).comp
      continuous_subtype_val).sub continuous_const⟩

theorem scalar_noise_measurable (T : ℝ≥0) : Measurable (scalarNoiseRecord T) := by
  apply (ProbabilityTheory.ContinuousMap.measurable_iff_eval _).mpr
  exact fun s => (measurable_brownian _).sub (measurable_brownian _)

/-- Use the already proved Brownian maximum estimate on one scalar
coordinate. The dummy product factors integrate out by their probability
laws. No physical reservoir enters the auxiliary process. -/
theorem scalar_noise_moments (T : ℝ≥0) (ht : 0<T) :
    MomentBound gaussianLimit (fun w => ‖scalarNoiseRecord T w‖) := by
  let i : BathPort 1 := (false,0)
  let μ := preparedLaw 0 1 1 0 0
  letI : IsProbabilityMeasure (gibbs 0 1 1 0 0) := gibbs_probability zero_lt_one le_rfl le_rfl
  have law : MeasurePreserving (fun z : PreparedSample 0 1 => z.2 i) μ gaussianLimit :=
    (measurePreserving_eval (fun _ => gaussianLimit) i).comp measurePreserving_snd
  have bd (z : PreparedSample 0 1) : ‖scalarNoiseRecord T (z.2 i)‖≤‖meshNoise T 1 z‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro s
    have a := (norm_le_pi_norm (meshNoise T 1 z s) (0,i)).trans
      ((meshNoise T 1 z).norm_coe_le_norm s)
    simpa [meshNoise,scalarNoiseRecord,faceRecord,bathPath] using a
  let d := 1/(4*(T:ℝ))
  have tp : 0<(T:ℝ) := ht
  have dp : 0<d := by unfold d; positivity
  have lim : d<1/(2*(T:ℝ)) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have a := meshNoise_exp_square_integrable (n:=0) (M:=1)
    zero_lt_one le_rfl le_rfl ht 1 dp lim
  have m := (scalar_noise_measurable T).norm
  refine ⟨m,fun _ => norm_nonneg _,fun k => ?_⟩
  apply (law.integrable_comp (m.pow_const k).aestronglyMeasurable).mp
  apply (a.const_mul (Real.exp ((k:ℝ)^2/(4*d)))).mono'
    (((m.pow_const k).comp law.measurable).aestronglyMeasurable)
  apply ae_of_all
  intro z
  change ‖‖scalarNoiseRecord T (z.2 i)‖^k‖≤_
  rw [Real.norm_of_nonneg (by positivity),←Real.exp_add]
  let r := ‖meshNoise T 1 z‖
  have e : r≤Real.exp r := by linarith only [Real.add_one_le_exp r]
  apply (pow_le_pow_left₀ (norm_nonneg _) ((bd z).trans e) k).trans
  rw [←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  change (k:ℝ)*r≤(k:ℝ)^2/(4*d)+d*r^2
  field_simp
  nlinarith only [sq_nonneg ((k:ℝ)-2*d*r)]

def gradientNoiseSize (T : ℝ≥0) (w : Ω) :=
  Real.sqrt 2*∑ i,‖scalarNoiseRecord T (w i)‖

theorem gradient_noise_moments (T : ℝ≥0) (ht : 0<T) :
    MomentBound P (gradientNoiseSize T) :=
  moment_mul (moment_constant (Real.sqrt_nonneg _))
    (moment_sum Finset.univ _ (fun i => moment_pull (u:=fun w : Ω => w i) (scalar_noise_moments T ht)
      (measurePreserving_eval (fun _ => gaussianLimit) i)))

theorem gradient_drive_bound (w : Ω) {T : ℝ≥0} {s : ℝ} (hs : s ∈ W T) :
    ‖gradientDrive w s-gradientDrive w 0‖≤gradientNoiseSize T w := by
  have a (i : Bool × I) :
      ‖Real.sqrt 2*gradientBrownian i w s.toNNReal-Real.sqrt 2*gradientBrownian i w 0‖≤
        gradientNoiseSize T w := by
    rw [←mul_sub,norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact ((scalarNoiseRecord T (w i)).norm_coe_le_norm ⟨s,hs⟩).trans
      (Finset.single_le_sum (f:=fun j => ‖scalarNoiseRecord T (w j)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have p : 0≤gradientNoiseSize T w := by unfold gradientNoiseSize; positivity
  rw [Prod.norm_def]
  apply max_le <;> apply (pi_norm_le_iff_of_nonneg p).mpr <;> intro i <;>
    simp only [gradientDrive,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,Real.toNNReal_zero]
  · exact a (false,i)
  · exact a (true,i)

end
end SlabHeat3D
