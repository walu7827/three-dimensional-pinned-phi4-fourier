import SlabHeat3D.M7Coercive

/-! # M7, R27 (256) at `α=0`: the unique minimizer on the closed graph space

The homogeneous part of `𝒟_0` is `⟨Mu,u⟩` with `M=diag(ℓ𝔄,ℓ^{-1}A_-^{-1},1,1)` on
the ambient space of `(E,vD,√wE_L,√wE_R)`. By `state_coercive` and the lower bound of
`C_0^{-1}`, it controls the whole graph norm on the closed graph space. Hence
`𝒟_0` has a unique minimizer there, and its minimum is `G_ℓ(0)=inf𝒟_0=𝒢`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
open scoped Real Topology NNReal ENNReal InnerProductSpace
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

local notation "HR" => Lp ℝ 2 (cellLaw.prod waveLaw)
local notation "LW" => Lp ℝ 2 waveLaw

variable {ν : ℝ} (p : 0<ν)

/-- The zero-width block operator `M_0=diag(ℓ𝔄,ℓ^{-1}C_0^{-1},1,1)`. -/
def zeroBlock (ℓ : ℝ) : Ambient →L[ℝ] Ambient :=
  (proj11.adjoint).comp ((ℓ • realCollision p).comp proj11)+
  (proj12.adjoint).comp ((ℓ⁻¹ • oddResolvent p 0).comp proj12)+traceOp

theorem zero_block_inner (ℓ : ℝ) (u v : Ambient) :
    ⟪zeroBlock p ℓ u,v⟫_ℝ=ℓ*⟪realCollision p (proj11 u),proj11 v⟫_ℝ+
      ℓ⁻¹*⟪oddResolvent p 0 (proj12 u),proj12 v⟫_ℝ+⟪proj21 u,proj21 v⟫_ℝ+
      ⟪proj22 u,proj22 v⟫_ℝ := by
  simp only [zeroBlock, traceOp, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, inner_add_left, inner_smul_left, conj_trivial,
    ContinuousLinearMap.adjoint_inner_left]
  ring

theorem zero_block_symm (ℓ : ℝ) (u v : Ambient) :
    ⟪zeroBlock p ℓ u,v⟫_ℝ=⟪u,zeroBlock p ℓ v⟫_ℝ := by
  rw [← real_inner_comm u, zero_block_inner, zero_block_inner]
  have e1 : ⟪realCollision p (proj11 u),proj11 v⟫_ℝ=⟪realCollision p (proj11 v),proj11 u⟫_ℝ := by
    rw [real_collision_symm, real_inner_comm]
  have e2 : ⟪oddResolvent p 0 (proj12 u),proj12 v⟫_ℝ=⟪oddResolvent p 0 (proj12 v),proj12 u⟫_ℝ := by
    rw [odd_resolvent_symm p le_rfl, real_inner_comm]
  rw [e1, e2, real_inner_comm (proj21 u), real_inner_comm (proj22 u)]

theorem embed_proj11 (E : GraphState ν) : proj11 (E.embed p)=E.vec := rfl
theorem embed_proj12 (E : GraphState ν) : proj12 (E.embed p)=E.vgrad := rfl
theorem embed_proj21 (E : GraphState ν) : proj21 (E.embed p)=E.toPrimitiveState.leftVec p := rfl
theorem embed_proj22 (E : GraphState ν) : proj22 (E.embed p)=E.toPrimitiveState.rightVec p := rfl

/-- **R27 §3: uniform coercivity at `α=0`** on the closed graph space. -/
theorem zero_block_lower {ℓ : ℝ} (hl : 0<ℓ) : ∃ m, 0 < m ∧ ∀ u ∈ graphClosure p,
    m*‖u‖^2 ≤ ⟪zeroBlock p ℓ u,u⟫_ℝ := by
  obtain ⟨C,C0,hC⟩ := state_coercive p
  set c1 := ‖realCollision p‖+0+1
  have c10 : 0<c1 := by positivity
  set Kc := C*(1/ℓ+1+c1*ℓ)+c1*ℓ+1+1
  have K0 : 0<Kc := by positivity
  refine ⟨1/Kc, by positivity, ?_⟩
  have range : ∀ E : GraphState ν, 1/Kc*‖E.embed p‖^2 ≤ ⟪zeroBlock p ℓ (E.embed p),E.embed p⟫_ℝ := by
    intro E
    rw [zero_block_inner, ambient_norm_sq, embed_proj11, embed_proj12, embed_proj21, embed_proj22,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    set A := ⟪realCollision p E.vec,E.vec⟫_ℝ
    set B := ⟪oddResolvent p 0 E.vgrad,E.vgrad⟫_ℝ
    set L := ‖E.toPrimitiveState.leftVec p‖^2
    set R := ‖E.toPrimitiveState.rightVec p‖^2
    set G := ‖E.vgrad‖^2
    have hA : 0 ≤ A := by
      have := real_collision_nonneg p E.vec; rwa [real_inner_comm] at this
    have hB : 0 ≤ B := by
      have := odd_resolvent_nonneg p le_rfl E.vgrad; rwa [real_inner_comm] at this
    have hL : 0 ≤ L := sq_nonneg _
    have hR : 0 ≤ R := sq_nonneg _
    have hG : G ≤ c1*B := by
      have := odd_resolvent_coercive p le_rfl E.vgrad
      rw [real_inner_comm] at this; exact this
    have hV : ‖E.vec‖^2 ≤ C*(A+L+G) := by
      have := hC E.toPrimitiveState
      rw [real_inner_comm] at this; exact this
    set Q := ℓ*A+ℓ⁻¹*B+L+R
    have qA : A ≤ Q/ℓ := by
      rw [le_div_iff₀ hl]; have : 0 ≤ ℓ⁻¹*B := by positivity
      linarith
    have qB : B ≤ ℓ*Q := by
      have : ℓ*Q=ℓ^2*A+B+ℓ*L+ℓ*R := by
        simp only [Q]; field_simp
      rw [this]; nlinarith [mul_nonneg (sq_nonneg ℓ) hA, mul_nonneg hl.le hL, mul_nonneg hl.le hR]
    have p1 : 0 ≤ ℓ*A := by positivity
    have p2 : 0 ≤ ℓ⁻¹*B := by positivity
    have qL : L ≤ Q := by linarith
    have qR : R ≤ Q := by linarith
    have hQ : 0 ≤ Q := hL.trans qL
    have qG : G ≤ c1*ℓ*Q := by
      calc G ≤ c1*B := hG
        _ ≤ c1*(ℓ*Q) := mul_le_mul_of_nonneg_left qB c10.le
        _ = _ := by ring
    have tot : ‖E.vec‖^2+G+L+R ≤ Kc*Q := by
      have h1 : C*(A+L+G) ≤ C*(Q/ℓ+Q+c1*ℓ*Q) :=
        mul_le_mul_of_nonneg_left (by linarith) C0.le
      have h2 : C*(Q/ℓ+Q+c1*ℓ*Q)=C*(1/ℓ+1+c1*ℓ)*Q := by ring
      simp only [Kc]; nlinarith
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ K0]
    linarith
  -- pass to the closure
  have cl : IsClosed {u : Ambient | 1/Kc*‖u‖^2 ≤ ⟪zeroBlock p ℓ u,u⟫_ℝ} :=
    isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (continuous_inner.comp ((zeroBlock p ℓ).continuous.prodMk continuous_id))
  intro u hu
  have sub : (graphRange p : Set Ambient) ⊆ {u : Ambient | 1/Kc*‖u‖^2 ≤ ⟪zeroBlock p ℓ u,u⟫_ℝ} := by
    rintro _ ⟨E, rfl⟩; exact range E
  have hu' : u ∈ closure (graphRange p : Set Ambient) := by rw [← graph_closure_coe]; exact hu
  exact (closure_minimal sub cl) hu'

/-- `F_0(u)=⟨M_0u,u⟩-2⟨r,u⟩+c`. -/
def zeroAmbient (ℓ : ℝ) (u : Ambient) : ℝ :=
  ⟪zeroBlock p ℓ u,u⟫_ℝ-2*⟪linearVec p,u⟫_ℝ+constPart (ν:=ν)

theorem zero_ambient_continuous (ℓ : ℝ) : Continuous (zeroAmbient p ℓ) := by
  unfold zeroAmbient
  exact ((continuous_inner.comp ((zeroBlock p ℓ).continuous.prodMk continuous_id)).sub
    (continuous_const.mul (continuous_inner.comp (continuous_const.prodMk continuous_id)))).add
    continuous_const

theorem zero_form_embed {ℓ : ℝ} (hl : 0<ℓ) (E : GraphState ν) :
    zeroForm p ℓ E=zeroAmbient p ℓ (E.embed p) := by
  unfold zeroAmbient
  rw [zero_block_inner, ambient_inner]
  have t1 := trace_square p (E.toPrimitiveState.left_traceL2 p) 1
  have t2 := trace_square p (E.toPrimitiveState.right_traceL2 p) (-1)
  have c4 : constPart (ν:=ν)=(∫ k, slabWeight ν k/4 ∂waveLaw)+∫ k, slabWeight ν k/4 ∂waveLaw := by
    unfold constPart; rw [integral_div, integral_div]; ring
  have g : E.grad ℓ=ℓ⁻¹ • E.vgrad := rfl
  have hl0 : ℓ ≠ 0 := hl.ne'
  unfold zeroForm
  rw [g, map_smul, inner_smul_left, inner_smul_right, c4]
  have e1 : (∫ k, slabWeight ν k*(E.right k+1/2)^2 ∂waveLaw)=
      ∫ k, slabWeight ν k*(E.right k- -1/2)^2 ∂waveLaw := by
    congr 1; funext k; ring
  rw [e1, show (1:ℝ)/2=1/2 from rfl] at *
  rw [t1, t2]
  simp only [conj_trivial]
  change _=ℓ*⟪realCollision p E.vec,E.vec⟫_ℝ+ℓ⁻¹*⟪oddResolvent p 0 E.vgrad,E.vgrad⟫_ℝ+
    ⟪E.toPrimitiveState.leftVec p,E.toPrimitiveState.leftVec p⟫_ℝ+
    ⟪E.toPrimitiveState.rightVec p,E.toPrimitiveState.rightVec p⟫_ℝ-
    2*(⟪(0:HR),E.vec⟫_ℝ+⟪(0:HR),E.vgrad⟫_ℝ+⟪halfWeight p,E.toPrimitiveState.leftVec p⟫_ℝ+
      ⟪-halfWeight p,E.toPrimitiveState.rightVec p⟫_ℝ)+_
  rw [inner_zero_left, inner_zero_left, inner_neg_left, real_collision_symm,
    real_inner_comm (oddResolvent p 0 _), odd_resolvent_symm p le_rfl]
  unfold PrimitiveState.leftVec PrimitiveState.rightVec
  field_simp
  ring

/-- `T_0=PM_0P+(1-P)`. -/
def zeroCompress (ℓ : ℝ) : Ambient →L[ℝ] Ambient :=
  projS p*zeroBlock p ℓ*projS p+(1-projS p)

theorem zero_compress_inner (ℓ : ℝ) (u v : Ambient) :
    ⟪zeroCompress p ℓ u,v⟫_ℝ=⟪zeroBlock p ℓ (projS p u),projS p v⟫_ℝ+
      ⟪u-projS p u,v-projS p v⟫_ℝ := by
  simp only [zeroCompress, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
  rw [inner_add_left, proj_symm]
  congr 1
  rw [inner_sub_right, proj_orth, sub_zero]

theorem zero_compress_isUnit {ℓ : ℝ} (hl : 0<ℓ) : IsUnit (zeroCompress p ℓ) := by
  obtain ⟨m,m0,hm⟩ := zero_block_lower p hl
  set T := zeroCompress p ℓ
  have hm' : 0 < min m 1 := lt_min m0 one_pos
  have low : ∀ u, min m 1*‖u‖^2 ≤ ⟪T u,u⟫_ℝ := by
    intro u
    rw [zero_compress_inner]
    have b := hm (projS p u) (proj_mem p u)
    have pyth : ‖u‖^2=‖projS p u‖^2+‖u-projS p u‖^2 := by
      have e : u=projS p u+(u-projS p u) := by abel
      have o : ⟪projS p u,u-projS p u⟫_ℝ=0 := by rw [real_inner_comm, proj_orth]
      conv_lhs => rw [e]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, o,
        proj_orth, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    rw [pyth, real_inner_self_eq_norm_sq]
    have q1 := mul_le_mul_of_nonneg_right (min_le_left m 1) (sq_nonneg ‖projS p u‖)
    have q2 := mul_le_mul_of_nonneg_right (min_le_right m 1) (sq_nonneg ‖u-projS p u‖)
    nlinarith
  have co : IsCoercive ((innerSL ℝ : Ambient →L[ℝ] Ambient →L[ℝ] ℝ).comp T) := by
    refine ⟨_, hm', fun u => ?_⟩
    have := low u
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    nlinarith [norm_nonneg u]
  set e := co.continuousLinearEquivOfBilin
  have he : (e : Ambient →L[ℝ] Ambient)=T := by
    ext1 v
    refine ext_inner_right ℝ fun w => ?_
    rw [ContinuousLinearEquiv.coe_coe, IsCoercive.continuousLinearEquivOfBilin_apply]; rfl
  exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ _).symm e, he⟩

/-- **R27 (256) at `α=0`:** `𝒟_0` has a unique minimizer on the closed graph space,
and every competitor exceeds the minimum by at least `m‖v-u‖²`. -/
theorem zero_closure_minimum {ℓ : ℝ} (hl : 0<ℓ) :
    ∃ m, 0 < m ∧ ∃ u ∈ graphClosure p, ∀ v ∈ graphClosure p,
      zeroAmbient p ℓ u+m*‖v-u‖^2 ≤ zeroAmbient p ℓ v := by
  obtain ⟨m,m0,hm⟩ := zero_block_lower p hl
  have hT : zeroCompress p ℓ*Ring.inverse (zeroCompress p ℓ)=1 :=
    Ring.mul_inverse_cancel _ (zero_compress_isUnit p hl)
  obtain ⟨u, hu⟩ : ∃ u, u=Ring.inverse (zeroCompress p ℓ) (projS p (linearVec p)) := ⟨_, rfl⟩
  have Tu : zeroCompress p ℓ u=projS p (linearVec p) := by
    rw [hu, ← ContinuousLinearMap.mul_apply, hT, ContinuousLinearMap.one_apply]
  have Tu' : projS p (zeroBlock p ℓ (projS p u))+(u-projS p u)=projS p (linearVec p) := by
    rw [← Tu]
    simp only [zeroCompress, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
  have PMPu : projS p (zeroBlock p ℓ (projS p u))=projS p (linearVec p) := by
    have := congrArg (projS p) Tu'
    rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub, proj_idem, proj_idem, sub_self,
      add_zero, proj_idem] at this
    exact this
  have uS : projS p u=u := by
    rw [PMPu] at Tu'
    have : u-projS p u=0 := by simpa using Tu'
    exact (sub_eq_zero.1 this).symm
  have umem : u ∈ graphClosure p := by rw [← uS]; exact proj_mem p u
  have PMu : projS p (zeroBlock p ℓ u)=projS p (linearVec p) := by rw [← PMPu, uS]
  have orth : ∀ w ∈ graphClosure p, ⟪zeroBlock p ℓ u-linearVec p,w⟫_ℝ=0 := by
    intro w hw
    rw [← proj_self p hw, ← proj_symm, ContinuousLinearMap.map_sub, PMu, sub_self, inner_zero_left]
  refine ⟨m, m0, u, umem, fun v hv => ?_⟩
  unfold zeroAmbient
  have w := Submodule.sub_mem _ hv umem
  have o : ⟪zeroBlock p ℓ u-linearVec p,v-u⟫_ℝ=0 := orth _ w
  have pos := hm (v-u) w
  have sym : ⟪zeroBlock p ℓ u,v⟫_ℝ=⟪zeroBlock p ℓ v,u⟫_ℝ := by
    rw [zero_block_symm, real_inner_comm]
  have ex : ⟪zeroBlock p ℓ (v-u),v-u⟫_ℝ=⟪zeroBlock p ℓ v,v⟫_ℝ-2*⟪zeroBlock p ℓ u,v⟫_ℝ+
      ⟪zeroBlock p ℓ u,u⟫_ℝ := by
    rw [ContinuousLinearMap.map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← sym]
    ring
  have o' : ⟪zeroBlock p ℓ u,v⟫_ℝ-⟪zeroBlock p ℓ u,u⟫_ℝ-(⟪linearVec p,v⟫_ℝ-⟪linearVec p,u⟫_ℝ)=0 := by
    rw [← inner_sub_right, ← inner_sub_right, ← inner_sub_left]; exact o
  linarith

/-- **M7: `G_ℓ(0)` is a minimum with a unique minimizer.** On the closed graph space
`𝒟_0` attains `G_ℓ(0)=inf𝒟_0` at exactly one point. -/
theorem m7_zero_unique_minimizer {ℓ : ℝ} (hl : 0<ℓ) :
    ∃ u ∈ graphClosure p, zeroAmbient p ℓ u=zeroWidth p ℓ ∧
      (∀ v ∈ graphClosure p, zeroAmbient p ℓ u ≤ zeroAmbient p ℓ v) ∧
      ∀ v ∈ graphClosure p, zeroAmbient p ℓ v ≤ zeroAmbient p ℓ u → v=u := by
  obtain ⟨m, m0, u, umem, hu⟩ := zero_closure_minimum p hl
  have umin : ∀ v ∈ graphClosure p, zeroAmbient p ℓ u ≤ zeroAmbient p ℓ v := fun v hv => by
    have := hu v hv; nlinarith [mul_nonneg m0.le (sq_nonneg ‖v-u‖)]
  have uniq : ∀ v ∈ graphClosure p, zeroAmbient p ℓ v ≤ zeroAmbient p ℓ u → v=u := by
    intro v hv h
    have := hu v hv
    have : m*‖v-u‖^2 ≤ 0 := by linarith
    have : ‖v-u‖^2=0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  have low : ∀ E : GraphState ν, zeroAmbient p ℓ u ≤ zeroForm p ℓ E := by
    intro E
    rw [zero_form_embed p hl]
    exact umin _ (Submodule.le_topologicalClosure _ ⟨E, rfl⟩)
  haveI : Nonempty (GraphState ν) := ⟨GraphState.zero⟩
  have val : zeroWidth p ℓ=zeroAmbient p ℓ u := by
    unfold zeroWidth
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (le_ciInf low)
    have open_set : IsOpen (zeroAmbient p ℓ ⁻¹' Iio (zeroAmbient p ℓ u+ε)) :=
      isOpen_Iio.preimage (zero_ambient_continuous p ℓ)
    have hu' : u ∈ zeroAmbient p ℓ ⁻¹' Iio (zeroAmbient p ℓ u+ε) := by
      simp only [mem_preimage, mem_Iio]; linarith
    have cl : u ∈ closure (graphRange p : Set Ambient) := by rw [← graph_closure_coe]; exact umem
    obtain ⟨_, hv, ⟨E, rfl⟩⟩ := mem_closure_iff_nhds.1 cl _ (open_set.mem_nhds hu')
    have bdd : BddBelow (Set.range fun E : GraphState ν => zeroForm p ℓ E) :=
      ⟨zeroAmbient p ℓ u, by rintro _ ⟨F, rfl⟩; exact low F⟩
    calc (⨅ E : GraphState ν, zeroForm p ℓ E) ≤ zeroForm p ℓ E := ciInf_le bdd E
      _ = zeroAmbient p ℓ (E.embed p) := zero_form_embed p hl E
      _ < _ := hv
  exact ⟨u, umem, val.symm, umin, uniq⟩

end
end SlabHeat3D
