import SlabHeat3D.M6Graph

/-! # M6, R27 (257)–(258): the first variation and the minimum

* `primitive_parts_slab`: for two primitive states,
  `⟨P,vQ'⟩+⟨vP',Q⟩=∫v(P_RQ_R-P_LQ_L)dk`.
* `primal_minimum`: if a normal-even `E∈𝒳` has an odd companion `O` with
  `O=-B_αv∂_xE`, `v∂_xO=-(𝔄+α)E` and `n_bvO_b=w(E_b-t_b)` (R27 (257)), then
  `E` minimizes (256) and `min𝒟_α=∑_bt_b∫w(t_b-E_b)dk`, the first equality of (258).
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
open scoped Real Topology NNReal ENNReal InnerProductSpace
noncomputable section

local notation "μ" => cellLaw.prod waveLaw
local notation "HR" => Lp ℝ 2 (cellLaw.prod waveLaw)

theorem inner_toLp_eq {f g : PacketPoint → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f,hg.toLp g⟫_ℝ=∫ x, f x*g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x a b
  rw [a, b]; exact mul_comm _ _

namespace PrimitiveState
variable {ν : ℝ} (P Q : PrimitiveState ν)

/-- **Integration by parts on the slab**, `⟨P,vQ'⟩+⟨vP',Q⟩=∫v(P_RQ_R-P_LQ_L)`. -/
theorem parts_slab :
    ⟪P.vec,Q.vgrad⟫_ℝ+⟪P.vgrad,Q.vec⟫_ℝ=
      ∫ k, normalVelocity ν k*(P.right k*Q.right k-P.left k*Q.left k) ∂waveLaw := by
  unfold vec vgrad
  rw [inner_toLp_eq, inner_toLp_eq]
  have i1 : Integrable (fun x : PacketPoint => P.e x*(normalVelocity ν x.2*Q.d x)) μ :=
    P.e_mem.integrable_mul Q.vd_mem
  have i2 : Integrable (fun x : PacketPoint => normalVelocity ν x.2*P.d x*Q.e x) μ :=
    P.vd_mem.integrable_mul Q.e_mem
  have hi : Integrable (fun x : PacketPoint => P.e x*(normalVelocity ν x.2*Q.d x)+
      normalVelocity ν x.2*P.d x*Q.e x) μ := i1.add i2
  rw [← integral_add i1 i2, integral_prod_symm _ hi]
  refine integral_congr_ae ?_
  filter_upwards [P.fiber, Q.fiber] with k ⟨hP, rP⟩ ⟨hQ, rQ⟩
  have pp := primitive_parts zero_le_one hP hQ (P.e0 k) (Q.e0 k)
  have e : (∫ X, (P.e (X,k)*(normalVelocity ν k*Q.d (X,k))+
      normalVelocity ν k*P.d (X,k)*Q.e (X,k)) ∂cellLaw)=
      normalVelocity ν k*∫ X in Ioc (0:ℝ) 1, ((P.e0 k+∫ Y in Ioc 0 X, P.d (Y,k))*Q.d (X,k)+
        P.d (X,k)*(Q.e0 k+∫ Y in Ioc 0 X, Q.d (Y,k))) := by
    rw [← cell_integral_eq, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun X hX => ?_
    rw [← rP X ⟨hX.1.le, hX.2⟩, ← rQ X ⟨hX.1.le, hX.2⟩]; ring
  rw [e, pp]
  unfold right left; ring

end PrimitiveState

variable {ν : ℝ} (p : 0<ν)

/-- A trace function: measurable with `|v|a²` integrable. -/
def TraceL2 (ν : ℝ) (a : SlabWave → ℝ) : Prop :=
  Measurable a ∧ Integrable (fun k => exitSpeed ν k*a k^2) waveLaw

include p in
theorem traceL2_const (c : ℝ) : TraceL2 ν (fun _ => c) := by
  refine ⟨measurable_const, ?_⟩
  refine (integrable_const (1/ν*c^2)).mono' (((exit_speed_meas ν).mul measurable_const).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun k => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exit_speed_nonneg ν k) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (exit_speed_le p k) (sq_nonneg _)

theorem traceL2_add {a b : SlabWave → ℝ} (ha : TraceL2 ν a) (hb : TraceL2 ν b) :
    TraceL2 ν (fun k => a k+b k) := by
  refine ⟨ha.1.add hb.1, ?_⟩
  refine ((ha.2.add hb.2).const_mul 2).mono'
    (((exit_speed_meas ν).mul ((ha.1.add hb.1).pow_const 2)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun k => ?_)
  have hs := exit_speed_nonneg ν k
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs (sq_nonneg _))]
  simp only [Pi.add_apply]
  nlinarith [mul_nonneg hs (sq_nonneg (a k-b k))]

theorem traceL2_smul {a : SlabWave → ℝ} (ha : TraceL2 ν a) (c : ℝ) :
    TraceL2 ν (fun k => c*a k) := by
  refine ⟨measurable_const.mul ha.1, (ha.2.const_mul (c^2)).congr
    (Filter.Eventually.of_forall fun k => by ring)⟩

theorem traceL2_sub {a b : SlabWave → ℝ} (ha : TraceL2 ν a) (hb : TraceL2 ν b) :
    TraceL2 ν (fun k => a k-b k) := by
  have := traceL2_add ha (traceL2_smul hb (-1))
  exact ⟨ha.1.sub hb.1, this.2.congr (Filter.Eventually.of_forall fun k => by ring)⟩

/-- Weighted products of trace functions are integrable. -/
theorem traceL2_mul {a b : SlabWave → ℝ} (ha : TraceL2 ν a) (hb : TraceL2 ν b)
    {f : SlabWave → ℝ} (mf : Measurable f) (hf : ∀ k, |f k| ≤ exitSpeed ν k) :
    Integrable (fun k => f k*a k*b k) waveLaw := by
  refine (ha.2.add hb.2).mono' ((mf.mul ha.1).mul hb.1).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k => ?_)
  have hs := exit_speed_nonneg ν k
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 := hf k
  have h2 : |a k| * |b k| ≤ a k^2+b k^2 := by
    nlinarith [sq_nonneg (|a k|-|b k|), sq_abs (a k), sq_abs (b k), abs_nonneg (a k), abs_nonneg (b k)]
  calc |f k| * |a k| * |b k| = |f k| * (|a k| * |b k|) := by ring
    _ ≤ exitSpeed ν k*(a k^2+b k^2) :=
        mul_le_mul h1 h2 (by positivity) hs
    _ = _ := by simp only [Pi.add_apply]; ring

include p in
theorem slab_weight_abs (k : SlabWave) : |slabWeight ν k| ≤ exitSpeed ν k := by
  rw [abs_of_nonneg (slab_weight_nonneg p k)]; exact slab_weight_le p k

include p in
theorem velocity_abs_le (k : SlabWave) : |normalVelocity ν k| ≤ exitSpeed ν k :=
  (normal_velocity_abs p k).le

namespace PrimitiveState
variable (P : PrimitiveState ν)
include p

theorem left_traceL2 : TraceL2 ν P.left := ⟨P.e0_meas, P.left_sq_integrable p⟩
theorem right_traceL2 : TraceL2 ν P.right := ⟨P.right_measurable, P.right_sq_integrable p⟩

end PrimitiveState

section Minimum
variable {ℓ α : ℝ} (hα : 0<α)

theorem sym_expand {S : HR →L[ℝ] HR} (hS : ∀ u v, ⟪S u,v⟫_ℝ=⟪u,S v⟫_ℝ) (x y : HR) :
    ⟪x,S x⟫_ℝ-⟪y,S y⟫_ℝ=⟪x-y,S (x-y)⟫_ℝ+2*⟪y,S x⟫_ℝ-2*⟪y,S y⟫_ℝ := by
  have : ⟪x,S y⟫_ℝ=⟪y,S x⟫_ℝ := by rw [← hS, real_inner_comm]
  simp only [map_sub, inner_sub_left, inner_sub_right]; linarith

include p hα in
theorem shifted_nonneg (u : HR) : 0 ≤ ⟪u,shiftedCollision p α u⟫_ℝ := by
  rw [shifted_inner]
  have := real_collision_nonneg p u
  positivity

variable (E : GraphState ν) (O : PrimitiveState ν)
    (h1 : O.vec=-(realResolvent p hα (E.grad ℓ)))
    (h2 : O.grad ℓ=-(shiftedCollision p α E.vec))
    (h3 : ∀ᵐ k ∂waveLaw, normalVelocity ν k*O.left k=-(slabWeight ν k*(E.left k-1/2)))
    (h4 : ∀ᵐ k ∂waveLaw, normalVelocity ν k*O.right k=slabWeight ν k*(E.right k+1/2))
include h1 h2 h3 h4

/-- **The first variation** (R27 §3): for every primitive state `φ`,
`ℓ(⟨E,(𝔄+α)φ⟩+⟨G_E,B_αG_φ⟩)=-∑_b∫wφ_b(E_b-t_b)`. -/
theorem first_variation (hl : 0<ℓ) (φ : PrimitiveState ν) :
    ℓ*(⟪E.vec,shiftedCollision p α φ.vec⟫_ℝ+⟪E.grad ℓ,realResolvent p hα (φ.grad ℓ)⟫_ℝ)=
      -∫ k, (slabWeight ν k*φ.right k*(E.right k+1/2)+slabWeight ν k*φ.left k*(E.left k-1/2))
        ∂waveLaw := by
  have g1 : ⟪E.vec,shiftedCollision p α φ.vec⟫_ℝ=-(ℓ⁻¹*⟪φ.vec,O.vgrad⟫_ℝ) := by
    rw [← shifted_symm, ← neg_neg (shiftedCollision p α E.vec), ← h2]
    change ⟪-(ℓ⁻¹ • O.vgrad),φ.vec⟫_ℝ=_
    rw [inner_neg_left, inner_smul_left, real_inner_comm]; simp
  have g2 : ⟪E.grad ℓ,realResolvent p hα (φ.grad ℓ)⟫_ℝ=-(ℓ⁻¹*⟪φ.vgrad,O.vec⟫_ℝ) := by
    rw [← resolvent_symm, ← neg_neg (realResolvent p hα (E.grad ℓ)), ← h1]
    change ⟪-O.vec,ℓ⁻¹ • φ.vgrad⟫_ℝ=_
    rw [inner_neg_left, inner_smul_right, real_inner_comm]
  rw [g1, g2]
  have hl0 : ℓ ≠ 0 := hl.ne'
  have ps := φ.parts_slab O
  have e : ℓ*(-(ℓ⁻¹*⟪φ.vec,O.vgrad⟫_ℝ)+-(ℓ⁻¹*⟪φ.vgrad,O.vec⟫_ℝ))=
      -(⟪φ.vec,O.vgrad⟫_ℝ+⟪φ.vgrad,O.vec⟫_ℝ) := by field_simp; ring
  rw [e, ps]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h3, h4] with k a b
  linear_combination φ.right k*b-φ.left k*a

/-- **Completing the square.** -/
theorem primal_square (hl : 0<ℓ) (φ : GraphState ν) :
    primalForm p ℓ hα φ-primalForm p ℓ hα E=
      ℓ*(⟪φ.vec-E.vec,shiftedCollision p α (φ.vec-E.vec)⟫_ℝ+
        ⟪φ.grad ℓ-E.grad ℓ,realResolvent p hα (φ.grad ℓ-E.grad ℓ)⟫_ℝ)+
      ∫ k, (slabWeight ν k*(φ.left k-E.left k)*(φ.left k-E.left k)+
        slabWeight ν k*(φ.right k-E.right k)*(φ.right k-E.right k)) ∂waveLaw := by
  have sT := sym_expand (shifted_symm p (α:=α)) φ.vec E.vec
  have sB := sym_expand (resolvent_symm p hα) (φ.grad ℓ) (E.grad ℓ)
  have fφ := first_variation p hα E O h1 h2 h3 h4 hl φ.toPrimitiveState
  have fE := first_variation p hα E O h1 h2 h3 h4 hl E.toPrimitiveState
  have wm := slab_weight_measurable ν
  have wb := slab_weight_abs p (ν:=ν)
  have c1 := traceL2_const p (ν:=ν) (1/2)
  have c2 := traceL2_const p (ν:=ν) (-1/2)
  have φL := φ.toPrimitiveState.left_traceL2 p
  have φR := φ.toPrimitiveState.right_traceL2 p
  have EL := E.toPrimitiveState.left_traceL2 p
  have ER := E.toPrimitiveState.right_traceL2 p
  have aφL := traceL2_sub φL c1
  have aφR := traceL2_sub φR c2
  have aEL := traceL2_sub EL c1
  have aER := traceL2_sub ER c2
  have iX1 := traceL2_mul aφL aφL wm wb
  have iX2 := traceL2_mul aφR aφR wm wb
  have iY1 := traceL2_mul aEL aEL wm wb
  have iY2 := traceL2_mul aER aER wm wb
  have iVφ := (traceL2_mul φR aER wm wb).add (traceL2_mul φL aEL wm wb)
  have iVE := (traceL2_mul ER aER wm wb).add (traceL2_mul EL aEL wm wb)
  have sq : ∀ (a : SlabWave → ℝ) (c : ℝ), (∫ k, slabWeight ν k*(a k-c)^2 ∂waveLaw)=
      ∫ k, slabWeight ν k*(a k-c)*(a k-c) ∂waveLaw := fun a c =>
    integral_congr_ae (Filter.Eventually.of_forall fun k => by ring)
  have key : (∫ k, (slabWeight ν k*(φ.left k-E.left k)*(φ.left k-E.left k)+
      slabWeight ν k*(φ.right k-E.right k)*(φ.right k-E.right k)) ∂waveLaw)=
      ((∫ k, slabWeight ν k*(φ.left k-1/2)*(φ.left k-1/2) ∂waveLaw)+
        ∫ k, slabWeight ν k*(φ.right k- -1/2)*(φ.right k- -1/2) ∂waveLaw)-
      ((∫ k, slabWeight ν k*(E.left k-1/2)*(E.left k-1/2) ∂waveLaw)+
        ∫ k, slabWeight ν k*(E.right k- -1/2)*(E.right k- -1/2) ∂waveLaw)-
      2*(∫ k, (slabWeight ν k*φ.right k*(E.right k- -1/2)+slabWeight ν k*φ.left k*(E.left k-1/2))
        ∂waveLaw)+
      2*(∫ k, (slabWeight ν k*E.right k*(E.right k- -1/2)+slabWeight ν k*E.left k*(E.left k-1/2))
        ∂waveLaw) := by
    rw [← integral_add iX1 iX2, ← integral_add iY1 iY2, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub, ← integral_sub, ← integral_add]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      ring
    all_goals first
      | exact ((iX1.add iX2).sub (iY1.add iY2)).sub (iVφ.const_mul 2)
      | exact (iX1.add iX2).sub (iY1.add iY2)
      | exact iX1.add iX2
      | exact iY1.add iY2
      | exact iVφ.const_mul 2
      | exact iVE.const_mul 2
  have r1 : ∀ k, E.right k- -1/2=E.right k+1/2 := fun k => by ring
  have r2 : ∀ k, φ.right k- -1/2=φ.right k+1/2 := fun k => by ring
  simp only [r1, r2] at key
  unfold primalForm
  rw [sq φ.left, sq E.left, key]
  have q1 : (∫ k, slabWeight ν k*(φ.right k+1/2)^2 ∂waveLaw)=
      ∫ k, slabWeight ν k*(φ.right k+1/2)*(φ.right k+1/2) ∂waveLaw :=
    integral_congr_ae (Filter.Eventually.of_forall fun k => by ring)
  have q2 : (∫ k, slabWeight ν k*(E.right k+1/2)^2 ∂waveLaw)=
      ∫ k, slabWeight ν k*(E.right k+1/2)*(E.right k+1/2) ∂waveLaw :=
    integral_congr_ae (Filter.Eventually.of_forall fun k => by ring)
  rw [q1, q2]
  linear_combination ℓ*sT+ℓ*sB+2*fφ-2*fE

/-- **R27 (257)–(258): the minimum.** Under the hypotheses of `first_variation`,
`E` minimizes (256) and `min𝒟_α=∑_bt_b∫w(t_b-E_b)dk`. -/
theorem primal_minimum (hl : 0<ℓ) :
    (∀ φ : GraphState ν, primalForm p ℓ hα E ≤ primalForm p ℓ hα φ) ∧
      primalWidth p ℓ hα=∫ k, (slabWeight ν k*(1/2)*(1/2-E.left k)+
        slabWeight ν k*(-1/2)*(-1/2-E.right k)) ∂waveLaw := by
  have low : ∀ φ : GraphState ν, primalForm p ℓ hα E ≤ primalForm p ℓ hα φ := by
    intro φ
    have h := primal_square p hα E O h1 h2 h3 h4 hl φ
    have t1 := shifted_nonneg p hα (φ.vec-E.vec)
    have t2 := resolvent_nonneg p hα (φ.grad ℓ-E.grad ℓ)
    have t3 : 0 ≤ ∫ k, (slabWeight ν k*(φ.left k-E.left k)*(φ.left k-E.left k)+
        slabWeight ν k*(φ.right k-E.right k)*(φ.right k-E.right k)) ∂waveLaw :=
      integral_nonneg fun k => by
        have := slab_weight_nonneg p k
        simp only [Pi.zero_apply]
        nlinarith [mul_nonneg this (mul_self_nonneg (φ.left k-E.left k)),
          mul_nonneg this (mul_self_nonneg (φ.right k-E.right k))]
    nlinarith [mul_nonneg hl.le (add_nonneg t1 t2)]
  refine ⟨low, ?_⟩
  have val : primalForm p ℓ hα E=∫ k, (slabWeight ν k*(1/2)*(1/2-E.left k)+
      slabWeight ν k*(-1/2)*(-1/2-E.right k)) ∂waveLaw := by
    have fE := first_variation p hα E O h1 h2 h3 h4 hl E.toPrimitiveState
    have wm := slab_weight_measurable ν
    have wb := slab_weight_abs p (ν:=ν)
    have c1 := traceL2_const p (ν:=ν) (1/2)
    have c2 := traceL2_const p (ν:=ν) (-1/2)
    have EL := E.toPrimitiveState.left_traceL2 p
    have ER := E.toPrimitiveState.right_traceL2 p
    have aEL := traceL2_sub EL c1
    have aER := traceL2_sub ER c2
    have iY1 := traceL2_mul aEL aEL wm wb
    have iY2 := traceL2_mul aER aER wm wb
    have iVE := (traceL2_mul ER aER wm wb).add (traceL2_mul EL aEL wm wb)
    unfold primalForm
    have q : (∫ k, slabWeight ν k*(E.left k-1/2)^2 ∂waveLaw)+
        (∫ k, slabWeight ν k*(E.right k+1/2)^2 ∂waveLaw)-
        (∫ k, (slabWeight ν k*E.right k*(E.right k- -1/2)+slabWeight ν k*E.left k*(E.left k-1/2))
          ∂waveLaw)=
        ∫ k, (slabWeight ν k*(1/2)*(1/2-E.left k)+slabWeight ν k*(-1/2)*(-1/2-E.right k)) ∂waveLaw := by
      have e1 : (∫ k, slabWeight ν k*(E.left k-1/2)^2 ∂waveLaw)=
          ∫ k, slabWeight ν k*(E.left k-1/2)*(E.left k-1/2) ∂waveLaw :=
        integral_congr_ae (Filter.Eventually.of_forall fun k => by ring)
      have e2 : (∫ k, slabWeight ν k*(E.right k+1/2)^2 ∂waveLaw)=
          ∫ k, slabWeight ν k*(E.right k- -1/2)*(E.right k- -1/2) ∂waveLaw :=
        integral_congr_ae (Filter.Eventually.of_forall fun k => by ring)
      rw [e1, e2, ← integral_add iY1 iY2, ← integral_sub]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        ring
      · exact iY1.add iY2
      · exact iVE
    have r1 : ∀ k, E.right k- -1/2=E.right k+1/2 := fun k => by ring
    simp only [r1] at q
    linear_combination fE+q
  rw [val.symm]
  unfold primalWidth
  haveI : Nonempty (GraphState ν) := ⟨E⟩
  apply le_antisymm
  · exact ciInf_le ⟨primalForm p ℓ hα E, by rintro _ ⟨φ, rfl⟩; exact low φ⟩ E
  · exact le_ciInf low

end Minimum

end
end SlabHeat3D
