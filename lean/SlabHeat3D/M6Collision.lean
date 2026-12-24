import SlabHeat3D.JointCollisionPair
import SlabHeat3D.CollisionPositive
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! # M6, R27 §3: the collision operator on real functions

R27 §3 works with real functions. On `L²(dX dk;ℝ)` we take
`𝔄 f=Re A(f)`, with `A=jointCollision` the collision operator acting in every
normal cell. It is symmetric and positive (`real_collision_symm`,
`real_collision_nonneg`). For `α>0`, `B_α=(𝔄+α)⁻¹` exists by Lax–Milgram
(`realResolvent`). On normal-odd functions it is the `(A_-+α)⁻¹` of (256).
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
open scoped Real Topology NNReal ENNReal InnerProductSpace ComplexConjugate
noncomputable section

local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "D" => Lp (Lp ℂ 2 waveLaw) 2 cellLaw
local notation "HR" => Lp ℝ 2 (cellLaw.prod waveLaw)

variable {ν : ℝ} (p : 0<ν)

/-- The collision form is nonnegative on every complex state. -/
theorem joint_collision_re_nonneg (g : H) : 0≤RCLike.re ⟪g,jointCollision p g⟫_ℂ := by
  let S := (waveSliceEquiv : H ≃ₗᵢ[ℂ] D)
  let A := bareCollisionOperator ν p
  have e1 : ⟪g,jointCollision p g⟫_ℂ=⟪S g,S (jointCollision p g)⟫_ℂ :=
    (LinearIsometryEquiv.inner_map_map S _ _).symm
  have e2 : S (jointCollision p g)=A.compLpL 2 cellLaw (S g) := by
    change S (S.symm (A.compLpL 2 cellLaw (S g)))=_
    exact S.apply_symm_apply _
  rw [e1, e2, MeasureTheory.L2.inner_def]
  have ae := ContinuousLinearMap.coeFn_compLpL A (S g)
  have key : ∀ᵐ X ∂cellLaw, ⟪(S g) X,(A.compLpL 2 cellLaw (S g)) X⟫_ℂ=⟪(S g) X,A ((S g) X)⟫_ℂ :=
    ae.mono fun X h => by rw [h]
  erw [integral_congr_ae key]
  have hint : Integrable (fun X => ⟪(S g) X,A ((S g) X)⟫_ℂ) cellLaw := by
    have := MeasureTheory.L2.integrable_inner (𝕜:=ℂ) (S g) (A.compLpL 2 cellLaw (S g))
    exact this.congr (ae.mono fun X h => by simp only [h])
  erw [← integral_re hint]
  refine integral_nonneg fun X => ?_
  have pos := (bare_collision_isPositive p).re_inner_nonneg_right ((S g) X)
  simpa using pos

/-- Real functions inside the complex states. -/
def realEmbed : HR →L[ℝ] H := Complex.ofRealCLM.compLpL 2 μ

/-- The real part of a complex state. -/
def realPart : H →L[ℝ] HR := Complex.reCLM.compLpL 2 μ

theorem real_smul_complex (c : ℝ) (g : H) : c • g=(c:ℂ) • g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul c g, Lp.coeFn_smul (c:ℂ) g] with x a b
  rw [a, b]; exact Complex.real_smul

theorem real_embed_norm (f : HR) : ‖realEmbed f‖≤‖f‖ := by
  have := (Complex.ofRealCLM.compLpL 2 μ).le_opNorm f
  refine this.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  exact (ContinuousLinearMap.norm_compLpL_le _).trans ((by rw [Complex.ofRealCLM_norm]))

theorem real_part_norm (z : H) : ‖realPart z‖≤‖z‖ := by
  have := (Complex.reCLM.compLpL 2 μ).le_opNorm z
  refine this.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  exact (ContinuousLinearMap.norm_compLpL_le _).trans ((by rw [Complex.reCLM_norm]))

/-- **The collision operator on real functions**, `𝔄f=Re A f`. -/
def realCollision : HR →L[ℝ] HR :=
  LinearMap.mkContinuous
    { toFun := fun f => realPart (jointCollision p (realEmbed f))
      map_add' := fun f g => by simp only [map_add]
      map_smul' := fun c f => by
        simp only [map_smul, RingHom.id_apply]
        rw [real_smul_complex, map_smul, ← real_smul_complex, map_smul] }
    ‖jointCollision p‖ (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖realPart (jointCollision p (realEmbed f))‖≤‖jointCollision p (realEmbed f)‖ :=
            real_part_norm _
        _ ≤ ‖jointCollision p‖*‖realEmbed f‖ := (jointCollision p).le_opNorm _
        _ ≤ ‖jointCollision p‖*‖f‖ := mul_le_mul_of_nonneg_left (real_embed_norm f) (norm_nonneg _))

theorem real_collision_apply (f : HR) :
    realCollision p f=realPart (jointCollision p (realEmbed f)) := rfl

theorem real_embed_ae (f : HR) : (realEmbed f : PacketPoint → ℂ) =ᵐ[μ] fun x => (f x : ℂ) :=
  ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM f

theorem real_part_ae (z : H) : (realPart z : PacketPoint → ℝ) =ᵐ[μ] fun x => (z x).re :=
  ContinuousLinearMap.coeFn_compLpL Complex.reCLM z

/-- `⟨f,Re z⟩=Re∫fz`, the bilinear pairing of `TwoSlot`-type responses. -/
theorem real_inner_realPart (f : HR) (z : H) :
    ⟪f,realPart z⟫_ℝ=(responsePair (realEmbed f) z).re := by
  rw [MeasureTheory.L2.inner_def]
  unfold responsePair
  have hint : Integrable (fun x => (realEmbed f) x*z x) μ :=
    (Lp.memLp (realEmbed f)).integrable_mul (Lp.memLp z)
  have hre : (∫ x, (realEmbed f) x*z x ∂μ).re=∫ x, ((realEmbed f) x*z x).re ∂μ := by
    have := integral_re hint; simpa using this.symm
  rw [hre]
  refine integral_congr_ae ?_
  filter_upwards [real_embed_ae f, real_part_ae z] with x a b
  rw [a, b]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact (real_inner_comm _ _).trans (by simp [inner, mul_comm])

theorem response_pair_comm (f y : H) : responsePair f y=responsePair y f := by
  unfold responsePair; congr 1; funext x; ring

/-- `⟨f,g⟩=Re∫fg` for real `f,g`. -/
theorem complex_inner_realEmbed (f : HR) (z : H) :
    ⟪realEmbed f,z⟫_ℂ=responsePair (realEmbed f) z := by
  rw [MeasureTheory.L2.inner_def]
  unfold responsePair
  refine integral_congr_ae ?_
  filter_upwards [real_embed_ae f] with x a
  rw [a]; simp [RCLike.inner_apply, mul_comm]

/-- **`𝔄` is symmetric.** -/
theorem real_collision_symm (f g : HR) : ⟪realCollision p f,g⟫_ℝ=⟪f,realCollision p g⟫_ℝ := by
  rw [real_inner_comm, real_collision_apply, real_collision_apply, real_inner_realPart,
    real_inner_realPart, ← joint_collision_exchange, response_pair_comm]

/-- **`𝔄` is positive.** -/
theorem real_collision_nonneg (f : HR) : 0≤⟪f,realCollision p f⟫_ℝ := by
  rw [real_collision_apply, real_inner_realPart, ← complex_inner_realEmbed]
  exact joint_collision_re_nonneg p _

theorem real_collision_le (f : HR) : ⟪f,realCollision p f⟫_ℝ≤‖realCollision p‖*‖f‖^2 := by
  calc ⟪f,realCollision p f⟫_ℝ≤‖f‖*‖realCollision p f‖ := real_inner_le_norm _ _
    _ ≤ ‖f‖*(‖realCollision p‖*‖f‖) :=
        mul_le_mul_of_nonneg_left ((realCollision p).le_opNorm f) (norm_nonneg _)
    _ = _ := by ring

/-- Cauchy–Schwarz for the positive form: `‖𝔄y‖²≤‖𝔄‖⟨y,𝔄y⟩`. -/
theorem real_collision_sq (y : HR) :
    ‖realCollision p y‖^2≤‖realCollision p‖*⟪y,realCollision p y⟫_ℝ := by
  set A := realCollision p
  set z := A y
  -- the quadratic `t ↦ ⟨y+tz,A(y+tz)⟩` is nonnegative
  have q : ∀ t : ℝ, 0≤⟪z,A z⟫_ℝ*(t*t)+(2*⟪z,z⟫_ℝ)*t+⟪y,A y⟫_ℝ := by
    intro t
    have h := real_collision_nonneg p (y+t • z)
    have sy : ⟪z,A y⟫_ℝ=⟪z,z⟫_ℝ := rfl
    have sz : ⟪y,A z⟫_ℝ=⟪z,z⟫_ℝ := by
      rw [← real_collision_symm, real_inner_comm]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial] at h
    rw [sy, sz] at h; nlinarith
  have d := discrim_le_zero q
  unfold discrim at d
  have hz : ⟪z,A z⟫_ℝ≤‖A‖*‖z‖^2 := real_collision_le p z
  have hy : 0≤⟪y,A y⟫_ℝ := real_collision_nonneg p y
  have zz : ⟪z,z⟫_ℝ=‖z‖^2 := real_inner_self_eq_norm_sq z
  rw [zz] at d
  have hA : 0≤‖A‖ := norm_nonneg _
  -- `4‖z‖⁴≤4⟨z,Az⟩⟨y,Ay⟩≤4‖A‖‖z‖²⟨y,Ay⟩`
  have : ‖z‖^2*‖z‖^2≤‖z‖^2*(‖A‖*⟪y,A y⟫_ℝ) := by nlinarith [mul_le_mul_of_nonneg_right hz hy]
  rcases (sq_nonneg ‖z‖).eq_or_lt with h0|h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_left this h0

variable {α : ℝ}

/-- `(𝔄+α)` as a coercive bilinear form for `α>0`. -/
def shiftedCollision (α : ℝ) : HR →L[ℝ] HR := realCollision p+α • ContinuousLinearMap.id ℝ HR

theorem shifted_collision_coercive (hα : 0<α) :
    IsCoercive ((innerSL ℝ : HR →L[ℝ] HR →L[ℝ] ℝ).comp (shiftedCollision p α)) := by
  refine ⟨α, hα, fun u => ?_⟩
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, shiftedCollision,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  have := real_collision_nonneg p u
  rw [real_inner_comm] at this
  nlinarith

/-- **`B_α=(𝔄+α)⁻¹`**, for `α>0`. -/
def realResolvent (hα : 0<α) : HR →L[ℝ] HR :=
  ((shifted_collision_coercive p hα).continuousLinearEquivOfBilin.symm : HR →L[ℝ] HR)

theorem shifted_equiv_apply (hα : 0<α) (v : HR) :
    (shifted_collision_coercive p hα).continuousLinearEquivOfBilin v=shiftedCollision p α v := by
  refine ext_inner_right ℝ fun w => ?_
  rw [IsCoercive.continuousLinearEquivOfBilin_apply]; rfl

theorem shifted_resolvent (hα : 0<α) (u : HR) :
    shiftedCollision p α (realResolvent p hα u)=u := by
  rw [← shifted_equiv_apply p hα]
  exact ContinuousLinearEquiv.apply_symm_apply _ _

theorem resolvent_shifted (hα : 0<α) (u : HR) :
    realResolvent p hα (shiftedCollision p α u)=u := by
  rw [← shifted_equiv_apply p hα]
  exact ContinuousLinearEquiv.symm_apply_apply _ _

theorem shifted_symm (u v : HR) :
    ⟪shiftedCollision p α u,v⟫_ℝ=⟪u,shiftedCollision p α v⟫_ℝ := by
  simp only [shiftedCollision, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial, real_collision_symm]

theorem shifted_inner (u : HR) :
    ⟪u,shiftedCollision p α u⟫_ℝ=⟪u,realCollision p u⟫_ℝ+α*‖u‖^2 := by
  simp only [shiftedCollision, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]

/-- `B_α` is symmetric. -/
theorem resolvent_symm (hα : 0<α) (u v : HR) :
    ⟪realResolvent p hα u,v⟫_ℝ=⟪u,realResolvent p hα v⟫_ℝ := by
  conv_lhs => rw [← shifted_resolvent p hα v]
  rw [← shifted_symm, shifted_resolvent]

/-- `⟨u,B_αu⟩≥α‖B_αu‖²`. -/
theorem resolvent_inner_lower (hα : 0<α) (u : HR) :
    α*‖realResolvent p hα u‖^2≤⟪u,realResolvent p hα u⟫_ℝ := by
  set y := realResolvent p hα u
  have e : ⟪u,y⟫_ℝ=⟪y,shiftedCollision p α y⟫_ℝ := by
    rw [real_inner_comm, shifted_resolvent]
  rw [e, shifted_inner]
  linarith [real_collision_nonneg p y]

theorem resolvent_nonneg (hα : 0<α) (u : HR) : 0≤⟪u,realResolvent p hα u⟫_ℝ :=
  le_trans (by positivity) (resolvent_inner_lower p hα u)

/-- `‖B_α‖≤1/α`. -/
theorem resolvent_norm_le (hα : 0<α) (u : HR) : ‖realResolvent p hα u‖≤‖u‖/α := by
  set y := realResolvent p hα u
  have h1 := resolvent_inner_lower p hα u
  have h2 : ⟪u,y⟫_ℝ≤‖u‖*‖y‖ := real_inner_le_norm _ _
  rw [le_div_iff₀ hα]
  rcases (norm_nonneg y).eq_or_lt with h0|h0
  · rw [← h0]; simp
  · nlinarith

/-- **`⟨u,B_αu⟩≥‖u‖²/(‖𝔄‖+α)`.** -/
theorem resolvent_inner_coercive (hα : 0<α) (u : HR) :
    ‖u‖^2≤(‖realCollision p‖+α)*⟪u,realResolvent p hα u⟫_ℝ := by
  set A := realCollision p
  set y := realResolvent p hα u
  have hu : u=A y+α • y := (shifted_resolvent p hα u).symm
  have e : ⟪u,y⟫_ℝ=⟪y,A y⟫_ℝ+α*‖y‖^2 := by
    rw [real_inner_comm, ← shifted_inner p, shifted_resolvent]
  rw [e]
  have nu : ‖u‖^2=‖A y‖^2+2*α*⟪y,A y⟫_ℝ+α^2*‖y‖^2 := by
    rw [hu, @norm_add_sq_real, norm_smul, inner_smul_right, real_inner_comm, Real.norm_eq_abs,
      abs_of_pos hα]; ring
  rw [nu]
  have c1 := real_collision_sq p y
  have c2 := real_collision_le p y
  have hA : 0≤‖A‖ := norm_nonneg _
  have hy := real_collision_nonneg p y
  nlinarith [mul_le_mul_of_nonneg_left c2 hα.le]

end
end SlabHeat3D
