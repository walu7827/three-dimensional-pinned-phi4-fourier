import SlabHeat3D.M6Collision
import SlabHeat3D.M6Fiber
import SlabHeat3D.ExitMeasurable
import SlabHeat3D.ImpactSeries

/-! # M6, R27 §3: the graph space and the slab functional (256)

Coordinates as in M5: normal cell position `X∈[0,1)` with physical position
`x=ℓX`, and wave `k∈SlabWave`, whose first angle is normal. The normal group
velocity is `v`, and `|v|` is `exitSpeed`. The face weight (255) is
`w=|v|(1-R)/(1+R)`, with `R=exitReflection`.

A state of the graph space `𝒳` is a real normal-even `E∈L²(dX dk)` given on
almost every normal fiber as a primitive `E(X,k)=E_L(k)+∫_0^X D`, with
`vD∈L²`. Its two traces are `E_L` and `E_R=E_L+∫_0^1D`. With `∂_x=ℓ^{-1}∂_X`
and `∫_0^ℓdx=ℓ∫_0^1dX`, the functional (256) is

`𝒟_α(E)=ℓ(⟨E,(𝔄+α)E⟩+⟨G,B_αG⟩)+∫w(E_L-½)²+∫w(E_R+½)²`, with `G=ℓ^{-1}vD`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
open scoped Real Topology NNReal ENNReal InnerProductSpace
noncomputable section

local notation "μ" => cellLaw.prod waveLaw
local notation "HR" => Lp ℝ 2 (cellLaw.prod waveLaw)

/-- The signed normal group velocity `v=∂_{k₁}Ω`. -/
def normalVelocity (ν : ℝ) (k : SlabWave) : ℝ :=
  Real.sin (normalAngle k.1)/bandFrequency (limitingNormalMass ν k.2.1 k.2.2) (normalAngle k.1)

/-- The face weight (255), `w=|v|(1-R)/(1+R)`. -/
def slabWeight (ν : ℝ) (k : SlabWave) : ℝ :=
  exitSpeed ν k*(1-exitReflection ν k)/(1+exitReflection ν k)

theorem normal_angle_measurable : Measurable normalAngle :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2*π) 0).measurable

theorem normal_velocity_measurable (ν : ℝ) : Measurable (normalVelocity ν) := by
  have ha : Measurable fun k : SlabWave => normalAngle k.1 := normal_angle_measurable.comp measurable_fst
  have hm : Measurable (fun k : SlabWave => limitingNormalMass ν k.2.1 k.2.2) := by
    unfold limitingNormalMass; fun_prop
  unfold normalVelocity bandFrequency
  exact (Real.continuous_sin.measurable.comp ha).div
    (Real.continuous_sqrt.measurable.comp ((hm.add measurable_const).sub
      (measurable_const.mul (Real.continuous_cos.measurable.comp ha))))

theorem band_ge {ν : ℝ} (p : 0<ν) (k : SlabWave) :
    ν≤bandFrequency (limitingNormalMass ν k.2.1 k.2.2) (normalAngle k.1) := by
  have h (u : WaveCircle) : (fourier 1 u).re≤1 :=
    (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  have m := limit_mass_positive p k.2.1 k.2.2
  apply le_of_sq_le_sq _ (band_frequency_pos m _).le
  rw [band_frequency_sq m, limitingNormalMass]
  linarith [h k.2.1, h k.2.2, Real.cos_le_one (normalAngle k.1)]

theorem normal_velocity_abs {ν : ℝ} (p : 0<ν) (k : SlabWave) :
    |normalVelocity ν k|=exitSpeed ν k := by
  unfold normalVelocity exitSpeed normalTravel
  rw [abs_div, abs_of_pos (band_frequency_pos (limit_mass_positive p k.2.1 k.2.2) _)]

theorem exit_speed_nonneg (ν : ℝ) (k : SlabWave) : 0 ≤ exitSpeed ν k := by
  unfold exitSpeed normalTravel bandFrequency; positivity

theorem exit_speed_le {ν : ℝ} (p : 0<ν) (k : SlabWave) : exitSpeed ν k≤1/ν := by
  unfold exitSpeed normalTravel
  exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) p (band_ge p k)

theorem exit_reflection_mem {ν : ℝ} (p : 0<ν) (k : SlabWave) : exitReflection ν k ∈ Icc (0:ℝ) 1 := by
  refine ⟨wall_reflectivity_nonneg _ _, ?_⟩
  unfold exitReflection wallReflectivity
  apply div_le_one_of_le₀ _ (by positivity)
  have hb := (band_frequency_pos (limit_mass_positive p k.2.1 k.2.2) (normalAngle k.1)).le
  nlinarith [abs_nonneg (Real.sin (normalAngle k.1))]

theorem slab_weight_nonneg {ν : ℝ} (p : 0<ν) (k : SlabWave) : 0≤ slabWeight ν k := by
  have h := exit_reflection_mem p k
  have hs := exit_speed_nonneg ν k
  unfold slabWeight
  apply div_nonneg (mul_nonneg hs (by linarith [h.2])) (by linarith [h.1])

theorem slab_weight_le {ν : ℝ} (p : 0<ν) (k : SlabWave) : slabWeight ν k≤exitSpeed ν k := by
  have h := exit_reflection_mem p k
  have hs := exit_speed_nonneg ν k
  unfold slabWeight
  rw [div_le_iff₀ (by linarith [h.1])]
  nlinarith [h.1, h.2]

theorem slab_weight_measurable (ν : ℝ) : Measurable (slabWeight ν) :=
  ((exit_speed_meas ν).mul (measurable_const.sub (exit_reflection_meas ν))).div
    (measurable_const.add (exit_reflection_meas ν))

/-- A primitive state: on almost every normal fiber `E(X,k)=E_L(k)+∫_0^XD`,
with `E,vD∈L²`. The odd part `O` of R27 §3 is such a state. -/
structure PrimitiveState (ν : ℝ) where
  e : PacketPoint → ℝ
  d : PacketPoint → ℝ
  e0 : SlabWave → ℝ
  e_mem : MemLp e 2 μ
  d_meas : Measurable d
  e0_meas : Measurable e0
  vd_mem : MemLp (fun x : PacketPoint => normalVelocity ν x.2*d x) 2 μ
  fiber : ∀ᵐ k ∂waveLaw, IntegrableOn (fun X => d (X,k)) (Ioc 0 1) ∧
    ∀ X ∈ Icc (0:ℝ) 1, e (X,k)=e0 k+∫ Y in Ioc 0 X, d (Y,k)

/-- **A state of the graph space `𝒳`** (R27 §3): a normal-even primitive state. -/
structure GraphState (ν : ℝ) extends PrimitiveState ν where
  even : ∀ᵐ x ∂μ, e (x.1,reflectNormal x.2)=e x

namespace PrimitiveState
variable {ν : ℝ} (E : PrimitiveState ν)

/-- The trace on the left face `X=0`. -/
def left (k : SlabWave) : ℝ := E.e0 k

/-- The trace on the right face `X=1`. -/
def right (k : SlabWave) : ℝ := E.e0 k+∫ Y in Ioc 0 1, E.d (Y,k)

/-- `E` as an element of `L²(dX dk)`. -/
def vec : HR := E.e_mem.toLp _

/-- `G=ℓ^{-1}vD=v∂_xE` as an element of `L²(dX dk)`. -/
def grad (ℓ : ℝ) : HR := ℓ⁻¹ • E.vd_mem.toLp _

/-- `vD=v∂_XE` as an element of `L²(dX dk)`. -/
def vgrad : HR := E.vd_mem.toLp _

end PrimitiveState

theorem cell_integral_eq (f : ℝ → ℝ) : (∫ X in Ioc (0:ℝ) 1, f X)=∫ X, f X ∂cellLaw := by
  unfold cellLaw; rw [integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]

namespace PrimitiveState
variable {ν : ℝ} (E : PrimitiveState ν)

/-- The fiber bound for the traces, `ν⁻¹∫E²+2∫|E||vD|`. -/
def traceBound (k : SlabWave) : ℝ :=
  (1/ν)*(∫ X, E.e (X,k)^2 ∂cellLaw)+2*∫ X, |E.e (X,k)| * |normalVelocity ν k*E.d (X,k)| ∂cellLaw

theorem right_measurable : Measurable E.right := by
  unfold right
  refine E.e0_meas.add ?_
  have : StronglyMeasurable (fun k : SlabWave => ∫ Y in Ioc (0:ℝ) 1, E.d (Y,k)) :=
    E.d_meas.stronglyMeasurable.integral_prod_left'
  exact this.measurable

theorem trace_bound_integrable : Integrable E.traceBound waveLaw := by
  have h1 : Integrable (fun x : PacketPoint => E.e x^2) μ := (memLp_two_iff_integrable_sq
    E.e_mem.aestronglyMeasurable).1 E.e_mem
  have h2 : Integrable (fun x : PacketPoint => |E.e x| * |normalVelocity ν x.2*E.d x|) μ := by
    have := (E.e_mem.integrable_mul E.vd_mem).abs
    exact this.congr (Filter.Eventually.of_forall fun x => by simp [abs_mul])
  exact (h1.integral_prod_right.const_mul _).add (h2.integral_prod_right.const_mul _)

variable (p : 0<ν)
include p

theorem fiber_trace_bound : ∀ᵐ k ∂waveLaw,
    exitSpeed ν k*E.left k^2 ≤ E.traceBound k ∧ exitSpeed ν k*E.right k^2 ≤ E.traceBound k := by
  filter_upwards [E.fiber] with k ⟨hF, hrep⟩
  set a := E.e0 k
  set F := fun X => E.d (X,k)
  have rep : ∀ X ∈ Ioc (0:ℝ) 1, a+∫ Y in Ioc 0 X, F Y=E.e (X,k) := fun X hX =>
    (hrep X ⟨hX.1.le, hX.2⟩).symm
  have q1 : (∫ X in Ioc (0:ℝ) 1, (a+∫ Y in Ioc 0 X, F Y)^2)=∫ X, E.e (X,k)^2 ∂cellLaw := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun X hX => by rw [rep X hX], cell_integral_eq]
  have q2 : (∫ X in Ioc (0:ℝ) 1, |a+∫ Y in Ioc 0 X, F Y| * |F X|)=
      ∫ X, |E.e (X,k)| * |E.d (X,k)| ∂cellLaw := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun X hX => by rw [rep X hX], cell_integral_eq]
  have q3 : exitSpeed ν k*(∫ X, |E.e (X,k)| * |E.d (X,k)| ∂cellLaw)=
      ∫ X, |E.e (X,k)| * |normalVelocity ν k*E.d (X,k)| ∂cellLaw := by
    rw [← integral_const_mul]; congr 1; funext X
    rw [abs_mul (normalVelocity ν k), normal_velocity_abs p]; ring
  have hs := exit_speed_nonneg ν k
  have hsv := exit_speed_le p k
  have i1 : 0 ≤ ∫ X, E.e (X,k)^2 ∂cellLaw := integral_nonneg fun _ => sq_nonneg _
  have fin : ∀ b : ℝ, b ≤ (∫ X, E.e (X,k)^2 ∂cellLaw)+2*∫ X, |E.e (X,k)| * |E.d (X,k)| ∂cellLaw →
      exitSpeed ν k*b ≤ E.traceBound k := by
    intro b hb
    unfold traceBound
    rw [← q3]
    calc exitSpeed ν k*b ≤ exitSpeed ν k*((∫ X, E.e (X,k)^2 ∂cellLaw)+
          2*∫ X, |E.e (X,k)| * |E.d (X,k)| ∂cellLaw) := mul_le_mul_of_nonneg_left hb hs
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hsv i1]
  constructor
  · apply fin
    have pl := primitive_trace_left zero_lt_one hF a
    rw [q1, q2] at pl; simpa using pl
  · apply fin
    have pr := primitive_trace_right zero_lt_one hF a
    rw [q1, q2] at pr; simpa [right] using pr

theorem left_sq_integrable : Integrable (fun k => exitSpeed ν k*E.left k^2) waveLaw := by
  refine E.trace_bound_integrable.mono'
    (((exit_speed_meas ν).mul (E.e0_meas.pow_const 2)).aestronglyMeasurable) ?_
  filter_upwards [E.fiber_trace_bound p] with k h
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exit_speed_nonneg ν k) (sq_nonneg _))]
  exact h.1

theorem right_sq_integrable : Integrable (fun k => exitSpeed ν k*E.right k^2) waveLaw := by
  refine E.trace_bound_integrable.mono'
    (((exit_speed_meas ν).mul (E.right_measurable.pow_const 2)).aestronglyMeasurable) ?_
  filter_upwards [E.fiber_trace_bound p] with k h
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exit_speed_nonneg ν k) (sq_nonneg _))]
  exact h.2

end PrimitiveState

variable {ν : ℝ} (p : 0<ν)

/-- **R27 (256)**, the slab functional at width `α>0`. -/
def primalForm (ℓ : ℝ) {α : ℝ} (hα : 0<α) (E : GraphState ν) : ℝ :=
  ℓ*(⟪E.vec,shiftedCollision p α E.vec⟫_ℝ+⟪E.grad ℓ,realResolvent p hα (E.grad ℓ)⟫_ℝ)+
    (∫ k, slabWeight ν k*(E.left k-1/2)^2 ∂waveLaw)+
    ∫ k, slabWeight ν k*(E.right k+1/2)^2 ∂waveLaw

/-- **`G_ℓ(α)=min 𝒟_α`** (R27 (256), paper (primal)), as the infimum over `𝒳`. -/
def primalWidth (ℓ : ℝ) {α : ℝ} (hα : 0<α) : ℝ :=
  ⨅ E : GraphState ν, primalForm p ℓ hα E

end
end SlabHeat3D
