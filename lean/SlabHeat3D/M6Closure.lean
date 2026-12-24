import SlabHeat3D.M6Primal
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # M6, R27 §3–§4: the closed graph space and real analyticity of `min𝒟_α`

The graph space `𝒳` is a real vector space. Its embedding
`E ↦ (E,vD,√w E_L,√w E_R)` into the Hilbert space
`P=L²(dXdk)²⊕L²(dk)²` is linear, and with `S` the closure of its range the
functional (256) is `F_α(u)=⟨u,T_αu⟩-2⟨r,u⟩+c` on `S`. The operator `T_α` is
coercive for `α>0`, so `inf𝒟_α=c-⟨r,T_α^{-1}r⟩`, a real-analytic function
of `α>0`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
open scoped Real Topology NNReal ENNReal InnerProductSpace
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

local notation "μ" => cellLaw.prod waveLaw
local notation "HR" => Lp ℝ 2 (cellLaw.prod waveLaw)
local notation "LW" => Lp ℝ 2 waveLaw

variable {ν : ℝ}

namespace PrimitiveState

/-- The sum of two primitive states. -/
def add (P Q : PrimitiveState ν) : PrimitiveState ν where
  e := fun x => P.e x+Q.e x
  d := fun x => P.d x+Q.d x
  e0 := fun k => P.e0 k+Q.e0 k
  e_mem := P.e_mem.add Q.e_mem
  d_meas := P.d_meas.add Q.d_meas
  e0_meas := P.e0_meas.add Q.e0_meas
  vd_mem := by
    convert P.vd_mem.add Q.vd_mem using 1
    funext x; simp [mul_add]
  fiber := by
    filter_upwards [P.fiber, Q.fiber] with k ⟨hP, rP⟩ ⟨hQ, rQ⟩
    refine ⟨hP.add hQ, fun X hX => ?_⟩
    have i : IntegrableOn (fun Y => P.d (Y,k)) (Ioc 0 X) := hP.mono_set (Ioc_subset_Ioc_right hX.2)
    have j : IntegrableOn (fun Y => Q.d (Y,k)) (Ioc 0 X) := hQ.mono_set (Ioc_subset_Ioc_right hX.2)
    rw [rP X hX, rQ X hX, integral_add i j]; ring

/-- A scalar multiple of a primitive state. -/
def smul (c : ℝ) (P : PrimitiveState ν) : PrimitiveState ν where
  e := fun x => c*P.e x
  d := fun x => c*P.d x
  e0 := fun k => c*P.e0 k
  e_mem := P.e_mem.const_mul c
  d_meas := measurable_const.mul P.d_meas
  e0_meas := measurable_const.mul P.e0_meas
  vd_mem := by
    convert P.vd_mem.const_mul c using 1
    funext x; ring
  fiber := by
    filter_upwards [P.fiber] with k ⟨hP, rP⟩
    refine ⟨hP.const_mul c, fun X hX => ?_⟩
    rw [rP X hX, integral_const_mul]; ring

/-- The zero state. -/
def zero : PrimitiveState ν where
  e := fun _ => 0
  d := fun _ => 0
  e0 := fun _ => 0
  e_mem := MemLp.zero'
  d_meas := measurable_const
  e0_meas := measurable_const
  vd_mem := by simp
  fiber := Filter.Eventually.of_forall fun k => ⟨integrableOn_zero, fun X _ => by simp⟩

end PrimitiveState

namespace GraphState

def add (E F : GraphState ν) : GraphState ν :=
  { E.toPrimitiveState.add F.toPrimitiveState with
    even := by
      filter_upwards [E.even, F.even] with x a b
      change E.e _+F.e _=E.e x+F.e x
      rw [a, b] }

def smul (c : ℝ) (E : GraphState ν) : GraphState ν :=
  { E.toPrimitiveState.smul c with
    even := by
      filter_upwards [E.even] with x a
      change c*E.e _=c*E.e x
      rw [a] }

def zero : GraphState ν :=
  { (PrimitiveState.zero : PrimitiveState ν) with
    even := Filter.Eventually.of_forall fun _ => rfl }

end GraphState

theorem inner_toLp_any {α : Type*} [MeasurableSpace α] {m : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    ⟪hf.toLp f,hg.toLp g⟫_ℝ=∫ x, f x*g x ∂m := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x a b
  rw [a, b]; exact mul_comm _ _

/-- The ambient Hilbert space `L²(dXdk)²⊕L²(dk)²`. -/
abbrev Ambient := WithLp 2 (WithLp 2 (HR × HR) × WithLp 2 (LW × LW))

theorem slab_weight_sqrt_mem (p : 0<ν) : MemLp (fun k => Real.sqrt (slabWeight ν k)) 2 waveLaw :=
  MemLp.of_bound ((slab_weight_measurable ν).sqrt.aestronglyMeasurable) (Real.sqrt (1/ν))
    (Filter.Eventually.of_forall fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((slab_weight_le p k).trans (exit_speed_le p k)))

theorem weighted_trace_mem (p : 0<ν) {a : SlabWave → ℝ} (ha : TraceL2 ν a) :
    MemLp (fun k => Real.sqrt (slabWeight ν k)*a k) 2 waveLaw := by
  refine (memLp_two_iff_integrable_sq
    (((slab_weight_measurable ν).sqrt.mul ha.1).aestronglyMeasurable)).2 ?_
  refine (traceL2_mul ha ha (slab_weight_measurable ν) (slab_weight_abs p)).congr
    (Filter.Eventually.of_forall fun k => ?_)
  simp only
  rw [mul_pow, Real.sq_sqrt (slab_weight_nonneg p k)]; ring

namespace PrimitiveState
variable (p : 0<ν) (P Q : PrimitiveState ν)

/-- `√w E_L∈L²(dk)`. -/
def leftVec : LW := (weighted_trace_mem p (P.left_traceL2 p)).toLp _
/-- `√w E_R∈L²(dk)`. -/
def rightVec : LW := (weighted_trace_mem p (P.right_traceL2 p)).toLp _

theorem left_add : (P.add Q).left=fun k => P.left k+Q.left k := rfl

theorem right_add_ae : ∀ᵐ k ∂waveLaw, (P.add Q).right k=P.right k+Q.right k := by
  filter_upwards [P.fiber, Q.fiber] with k ⟨hP, _⟩ ⟨hQ, _⟩
  change P.e0 k+Q.e0 k+∫ Y in Ioc (0:ℝ) 1, (P.d (Y,k)+Q.d (Y,k))=_
  rw [integral_add hP hQ]; unfold right; ring

theorem right_smul (c : ℝ) : (P.smul c).right=fun k => c*P.right k := by
  funext k
  change c*P.e0 k+∫ Y in Ioc (0:ℝ) 1, c*P.d (Y,k)=_
  rw [integral_const_mul]; unfold right; ring

theorem vec_add : (P.add Q).vec=P.vec+Q.vec := by
  apply Lp.ext
  filter_upwards [(P.add Q).e_mem.coeFn_toLp, P.e_mem.coeFn_toLp, Q.e_mem.coeFn_toLp,
    Lp.coeFn_add P.vec Q.vec] with x a b c d
  unfold vec at *; rw [a, d, Pi.add_apply, b, c]; rfl

theorem vgrad_add : (P.add Q).vgrad=P.vgrad+Q.vgrad := by
  apply Lp.ext
  filter_upwards [(P.add Q).vd_mem.coeFn_toLp, P.vd_mem.coeFn_toLp, Q.vd_mem.coeFn_toLp,
    Lp.coeFn_add P.vgrad Q.vgrad] with x a b c d
  unfold vgrad at *; rw [a, d, Pi.add_apply, b, c]; change _*(_+_)=_; ring

theorem vec_smul (c : ℝ) : (P.smul c).vec=c • P.vec := by
  apply Lp.ext
  filter_upwards [(P.smul c).e_mem.coeFn_toLp, P.e_mem.coeFn_toLp,
    Lp.coeFn_smul c P.vec] with x a b d
  unfold vec at *; rw [a, d, Pi.smul_apply, b]; rfl

theorem vgrad_smul (c : ℝ) : (P.smul c).vgrad=c • P.vgrad := by
  apply Lp.ext
  filter_upwards [(P.smul c).vd_mem.coeFn_toLp, P.vd_mem.coeFn_toLp,
    Lp.coeFn_smul c P.vgrad] with x a b d
  unfold vgrad at *; rw [a, d, Pi.smul_apply, b]; change _*(c*_)=c • (_*_); simp; ring

theorem leftVec_add : (P.add Q).leftVec p=P.leftVec p+Q.leftVec p := by
  apply Lp.ext
  unfold leftVec
  filter_upwards [MemLp.coeFn_toLp (weighted_trace_mem p ((P.add Q).left_traceL2 p)),
    MemLp.coeFn_toLp (weighted_trace_mem p (P.left_traceL2 p)),
    MemLp.coeFn_toLp (weighted_trace_mem p (Q.left_traceL2 p)), Lp.coeFn_add (MemLp.toLp _
      (weighted_trace_mem p (P.left_traceL2 p))) (MemLp.toLp _ (weighted_trace_mem p
      (Q.left_traceL2 p)))] with k a b c d
  rw [a, d, Pi.add_apply, b, c, left_add]; ring

theorem rightVec_add : (P.add Q).rightVec p=P.rightVec p+Q.rightVec p := by
  apply Lp.ext
  unfold rightVec
  filter_upwards [MemLp.coeFn_toLp (weighted_trace_mem p ((P.add Q).right_traceL2 p)),
    MemLp.coeFn_toLp (weighted_trace_mem p (P.right_traceL2 p)),
    MemLp.coeFn_toLp (weighted_trace_mem p (Q.right_traceL2 p)), Lp.coeFn_add (MemLp.toLp _
      (weighted_trace_mem p (P.right_traceL2 p))) (MemLp.toLp _ (weighted_trace_mem p
      (Q.right_traceL2 p))), P.right_add_ae Q] with k a b c d e
  rw [a, d, Pi.add_apply, b, c, e]; ring

theorem leftVec_smul (c : ℝ) : (P.smul c).leftVec p=c • P.leftVec p := by
  apply Lp.ext
  unfold leftVec
  filter_upwards [MemLp.coeFn_toLp (weighted_trace_mem p ((P.smul c).left_traceL2 p)),
    MemLp.coeFn_toLp (weighted_trace_mem p (P.left_traceL2 p)),
    Lp.coeFn_smul c (MemLp.toLp _ (weighted_trace_mem p (P.left_traceL2 p)))] with k a b d
  rw [a, d, Pi.smul_apply, b, smul_eq_mul]; change _*(c*_)=_; unfold left; ring

theorem rightVec_smul (c : ℝ) : (P.smul c).rightVec p=c • P.rightVec p := by
  apply Lp.ext
  unfold rightVec
  filter_upwards [MemLp.coeFn_toLp (weighted_trace_mem p ((P.smul c).right_traceL2 p)),
    MemLp.coeFn_toLp (weighted_trace_mem p (P.right_traceL2 p)),
    Lp.coeFn_smul c (MemLp.toLp _ (weighted_trace_mem p (P.right_traceL2 p)))] with k a b d
  rw [a, d, Pi.smul_apply, b, smul_eq_mul, right_smul]; ring

end PrimitiveState

namespace GraphState
variable (p : 0<ν)

/-- The embedding `E ↦ (E,vD,√wE_L,√wE_R)`. -/
def embed (E : GraphState ν) : Ambient :=
  WithLp.toLp 2 (WithLp.toLp 2 (E.vec,E.vgrad),
    WithLp.toLp 2 (E.toPrimitiveState.leftVec p,E.toPrimitiveState.rightVec p))

theorem embed_add (E F : GraphState ν) : (E.add F).embed p=E.embed p+F.embed p := by
  unfold embed
  change WithLp.toLp 2 (WithLp.toLp 2 ((E.toPrimitiveState.add F.toPrimitiveState).vec,_),
    WithLp.toLp 2 ((E.toPrimitiveState.add F.toPrimitiveState).leftVec p,
      (E.toPrimitiveState.add F.toPrimitiveState).rightVec p))=_
  rw [PrimitiveState.vec_add, PrimitiveState.leftVec_add, PrimitiveState.rightVec_add]
  change _=WithLp.toLp 2 (_+_,_+_)
  congr 2
  change WithLp.toLp 2 (_,(E.toPrimitiveState.add F.toPrimitiveState).vgrad)=_
  rw [PrimitiveState.vgrad_add]; rfl

theorem embed_smul (c : ℝ) (E : GraphState ν) : (E.smul c).embed p=c • E.embed p := by
  unfold embed
  change WithLp.toLp 2 (WithLp.toLp 2 ((E.toPrimitiveState.smul c).vec,
    (E.toPrimitiveState.smul c).vgrad),
    WithLp.toLp 2 ((E.toPrimitiveState.smul c).leftVec p,
      (E.toPrimitiveState.smul c).rightVec p))=_
  rw [PrimitiveState.vec_smul, PrimitiveState.vgrad_smul, PrimitiveState.leftVec_smul,
    PrimitiveState.rightVec_smul]; rfl

end GraphState

/-- The range of the embedding, a linear subspace of the ambient space. -/
def graphRange (p : 0<ν) : Submodule ℝ Ambient where
  carrier := {u | ∃ E : GraphState ν, E.embed p=u}
  add_mem' := by
    rintro _ _ ⟨E, rfl⟩ ⟨F, rfl⟩
    exact ⟨E.add F, GraphState.embed_add p E F⟩
  zero_mem' := by
    exact ⟨(GraphState.zero (ν:=ν)).smul 0, by rw [GraphState.embed_smul, zero_smul]⟩
  smul_mem' := by
    rintro c _ ⟨E, rfl⟩
    exact ⟨E.smul c, GraphState.embed_smul p c E⟩

/-- The closed graph space `S`. -/
def graphClosure (p : 0<ν) : Submodule ℝ Ambient := (graphRange p).topologicalClosure

instance (p : 0<ν) : CompleteSpace (graphClosure p) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

section Operator
variable (p : 0<ν)

def proj11 : Ambient →L[ℝ] HR := (WithLp.fstL 2 ℝ HR HR).comp (WithLp.fstL 2 ℝ _ _)
def proj12 : Ambient →L[ℝ] HR := (WithLp.sndL 2 ℝ HR HR).comp (WithLp.fstL 2 ℝ _ _)
def proj21 : Ambient →L[ℝ] LW := (WithLp.fstL 2 ℝ LW LW).comp (WithLp.sndL 2 ℝ _ _)
def proj22 : Ambient →L[ℝ] LW := (WithLp.sndL 2 ℝ LW LW).comp (WithLp.sndL 2 ℝ _ _)

theorem ambient_inner (u v : Ambient) :
    ⟪u,v⟫_ℝ=⟪proj11 u,proj11 v⟫_ℝ+⟪proj12 u,proj12 v⟫_ℝ+⟪proj21 u,proj21 v⟫_ℝ+
      ⟪proj22 u,proj22 v⟫_ℝ := by
  simp only [WithLp.prod_inner_apply, proj11, proj12, proj21, proj22,
    ContinuousLinearMap.comp_apply, WithLp.fstL_apply, WithLp.sndL_apply]
  rw [← add_assoc]; rfl

theorem ambient_norm_sq (u : Ambient) :
    ‖u‖^2=‖proj11 u‖^2+‖proj12 u‖^2+‖proj21 u‖^2+‖proj22 u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ambient_inner]
  simp only [real_inner_self_eq_norm_sq]

/-- `(𝔄+α)^{-1}` as a total function of `α`, the ring inverse. -/
def resolventFun (α : ℝ) : HR →L[ℝ] HR := Ring.inverse (shiftedCollision p α)

/-- `𝔄+α` as a unit for `α>0`. -/
def shiftedUnit {α : ℝ} (hα : 0<α) : (HR →L[ℝ] HR)ˣ :=
  ⟨shiftedCollision p α, realResolvent p hα,
    by ext1 u; exact shifted_resolvent p hα u, by ext1 u; exact resolvent_shifted p hα u⟩

theorem resolvent_fun_eq {α : ℝ} (hα : 0<α) : resolventFun p α=realResolvent p hα := by
  unfold resolventFun
  change Ring.inverse ((shiftedUnit p hα : (HR →L[ℝ] HR)ˣ) : HR →L[ℝ] HR)=_
  rw [Ring.inverse_unit]; rfl

theorem shifted_analytic (α : ℝ) : AnalyticAt ℝ (fun a => shiftedCollision p a) α := by
  unfold shiftedCollision
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)

theorem resolvent_analytic {α : ℝ} (hα : 0<α) : AnalyticAt ℝ (resolventFun p) α := by
  have h : AnalyticAt ℝ Ring.inverse (shiftedCollision p α) :=
    analyticAt_inverse (𝕜:=ℝ) (shiftedUnit p hα)
  exact h.comp (shifted_analytic p α)

theorem sandwich_analytic {E F F' G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedAddCommGroup G] [NormedSpace ℝ G] (A : F →L[ℝ] G) (B : E →L[ℝ] F')
    {f : ℝ → F' →L[ℝ] F} {α : ℝ} (hf : AnalyticAt ℝ f α) :
    AnalyticAt ℝ (fun a => A.comp ((f a).comp B)) α :=
  (((ContinuousLinearMap.compL ℝ E F G A).comp
    ((ContinuousLinearMap.compL ℝ E F' F).flip B)).analyticAt (f α)).comp hf

/-- The trace part `diag(0,0,1,1)`. -/
def traceOp : Ambient →L[ℝ] Ambient := (proj21.adjoint).comp proj21+(proj22.adjoint).comp proj22

/-- The block operator `M_α=diag(ℓ(𝔄+α),ℓ^{-1}B_α,1,1)` on the ambient space. -/
def blockOp (ℓ α : ℝ) : Ambient →L[ℝ] Ambient :=
  (proj11.adjoint).comp ((ℓ • shiftedCollision p α).comp proj11)+
  (proj12.adjoint).comp ((ℓ⁻¹ • resolventFun p α).comp proj12)+traceOp

theorem block_inner (ℓ α : ℝ) (u v : Ambient) :
    ⟪blockOp p ℓ α u,v⟫_ℝ=ℓ*⟪shiftedCollision p α (proj11 u),proj11 v⟫_ℝ+
      ℓ⁻¹*⟪resolventFun p α (proj12 u),proj12 v⟫_ℝ+⟪proj21 u,proj21 v⟫_ℝ+
      ⟪proj22 u,proj22 v⟫_ℝ := by
  simp only [blockOp, traceOp, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, inner_add_left, inner_smul_left, conj_trivial,
    ContinuousLinearMap.adjoint_inner_left]
  ring

theorem block_analytic (ℓ : ℝ) {α : ℝ} (hα : 0<α) : AnalyticAt ℝ (blockOp p ℓ) α := by
  have a1 : AnalyticAt ℝ (fun a => ℓ • shiftedCollision p a) α :=
    (shifted_analytic p α).const_smul (c:=ℓ)
  have a2 : AnalyticAt ℝ (fun a => ℓ⁻¹ • resolventFun p a) α :=
    (resolvent_analytic p hα).const_smul (c:=ℓ⁻¹)
  have h1 := sandwich_analytic proj11.adjoint proj11 a1
  have h2 := sandwich_analytic proj12.adjoint proj12 a2
  exact (h1.add h2).add (analyticAt_const (v:=traceOp))

theorem block_symm (ℓ : ℝ) {α : ℝ} (hα : 0<α) (u v : Ambient) :
    ⟪blockOp p ℓ α u,v⟫_ℝ=⟪u,blockOp p ℓ α v⟫_ℝ := by
  rw [← real_inner_comm u, block_inner, block_inner, resolvent_fun_eq p hα]
  have e1 : ⟪shiftedCollision p α (proj11 u),proj11 v⟫_ℝ=⟪shiftedCollision p α (proj11 v),proj11 u⟫_ℝ := by
    rw [shifted_symm, real_inner_comm]
  have e2 : ⟪realResolvent p hα (proj12 u),proj12 v⟫_ℝ=⟪realResolvent p hα (proj12 v),proj12 u⟫_ℝ := by
    rw [resolvent_symm, real_inner_comm]
  rw [e1, e2, real_inner_comm (proj21 u), real_inner_comm (proj22 u)]

/-- The coercivity constant `m=min(ℓα,ℓ^{-1}(‖𝔄‖+α)^{-1},1)`. -/
def blockConst (ℓ α : ℝ) : ℝ := min (min (ℓ*α) (ℓ⁻¹*(‖realCollision p‖+α)⁻¹)) 1

theorem block_const_pos {ℓ α : ℝ} (hl : 0<ℓ) (hα : 0<α) : 0<blockConst p ℓ α := by
  have : 0<‖realCollision p‖+α := by positivity
  exact lt_min (lt_min (by positivity) (by positivity)) one_pos

theorem block_lower (ℓ : ℝ) (hl : 0<ℓ) {α : ℝ} (hα : 0<α) (u : Ambient) :
    blockConst p ℓ α*‖u‖^2 ≤ ⟪blockOp p ℓ α u,u⟫_ℝ := by
  rw [block_inner, resolvent_fun_eq p hα, ambient_norm_sq]
  set a := proj11 u
  set b := proj12 u
  have h1 : α*‖a‖^2 ≤ ⟪shiftedCollision p α a,a⟫_ℝ := by
    rw [real_inner_comm, shifted_inner]; have := real_collision_nonneg p a; linarith
  have h2 := resolvent_inner_coercive p hα b
  have hc : 0<‖realCollision p‖+α := by positivity
  have h2' : (‖realCollision p‖+α)⁻¹*‖b‖^2 ≤ ⟪realResolvent p hα b,b⟫_ℝ := by
    rw [real_inner_comm, inv_mul_le_iff₀ hc]; linarith
  set m := blockConst p ℓ α
  have m1 : m ≤ ℓ*α := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : m ≤ ℓ⁻¹*(‖realCollision p‖+α)⁻¹ := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : m ≤ 1 := min_le_right _ _
  have r1 : m*‖a‖^2 ≤ ℓ*⟪shiftedCollision p α a,a⟫_ℝ := by
    calc m*‖a‖^2 ≤ (ℓ*α)*‖a‖^2 := mul_le_mul_of_nonneg_right m1 (sq_nonneg _)
      _ = ℓ*(α*‖a‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hl.le
  have r2 : m*‖b‖^2 ≤ ℓ⁻¹*⟪realResolvent p hα b,b⟫_ℝ := by
    calc m*‖b‖^2 ≤ (ℓ⁻¹*(‖realCollision p‖+α)⁻¹)*‖b‖^2 :=
          mul_le_mul_of_nonneg_right m2 (sq_nonneg _)
      _ = ℓ⁻¹*((‖realCollision p‖+α)⁻¹*‖b‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2' (by positivity)
  have r3 := mul_le_mul_of_nonneg_right m3 (sq_nonneg ‖proj21 u‖)
  have r4 := mul_le_mul_of_nonneg_right m3 (sq_nonneg ‖proj22 u‖)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith

/-- The orthogonal projection onto the closed graph space. -/
def projS : Ambient →L[ℝ] Ambient := (graphClosure p).starProjection

/-- `T_α=PM_αP+(1-P)`: the compression of `M_α` to `S`, extended by the identity. -/
def compressOp (ℓ α : ℝ) : Ambient →L[ℝ] Ambient :=
  projS p*blockOp p ℓ α*projS p+(1-projS p)

theorem compress_analytic (ℓ : ℝ) {α : ℝ} (hα : 0<α) : AnalyticAt ℝ (compressOp p ℓ) α := by
  have h := ((analyticAt_const (v:=projS p)).mul (block_analytic p ℓ hα)).mul
    (analyticAt_const (v:=projS p))
  exact h.add (analyticAt_const (v:=1-projS p))

theorem proj_symm (u v : Ambient) : ⟪projS p u,v⟫_ℝ=⟪u,projS p v⟫_ℝ :=
  Submodule.inner_starProjection_left_eq_right (K:=graphClosure p) u v

theorem proj_orth (u v : Ambient) : ⟪u-projS p u,projS p v⟫_ℝ=0 :=
  Submodule.starProjection_inner_eq_zero u _ (Submodule.starProjection_apply_mem _ _)

theorem compress_inner (ℓ α : ℝ) (u v : Ambient) :
    ⟪compressOp p ℓ α u,v⟫_ℝ=⟪blockOp p ℓ α (projS p u),projS p v⟫_ℝ+
      ⟪u-projS p u,v-projS p v⟫_ℝ := by
  simp only [compressOp, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
  rw [inner_add_left, proj_symm]
  congr 1
  rw [inner_sub_right, proj_orth, sub_zero]

theorem compress_lower (ℓ : ℝ) (hl : 0<ℓ) {α : ℝ} (hα : 0<α) (u : Ambient) :
    min (blockConst p ℓ α) 1*‖u‖^2 ≤ ⟪compressOp p ℓ α u,u⟫_ℝ := by
  rw [compress_inner]
  have b := block_lower p ℓ hl hα (projS p u)
  have pyth : ‖u‖^2=‖projS p u‖^2+‖u-projS p u‖^2 := by
    have e : u=projS p u+(u-projS p u) := by abel
    have o : ⟪projS p u,u-projS p u⟫_ℝ=0 := by rw [real_inner_comm, proj_orth]
    conv_lhs => rw [e]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, o,
      proj_orth, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
  rw [pyth, real_inner_self_eq_norm_sq]
  have m1 := min_le_left (blockConst p ℓ α) 1
  have m2 := min_le_right (blockConst p ℓ α) 1
  have q1 := mul_le_mul_of_nonneg_right m1 (sq_nonneg ‖projS p u‖)
  have q2 := mul_le_mul_of_nonneg_right m2 (sq_nonneg ‖u-projS p u‖)
  nlinarith

theorem compress_symm (ℓ : ℝ) {α : ℝ} (hα : 0<α) (u v : Ambient) :
    ⟪compressOp p ℓ α u,v⟫_ℝ=⟪u,compressOp p ℓ α v⟫_ℝ := by
  rw [← real_inner_comm u, compress_inner, compress_inner, block_symm p ℓ hα,
    real_inner_comm (u-_), real_inner_comm (blockOp p ℓ α (projS p v))]

theorem compress_isUnit (ℓ : ℝ) (hl : 0<ℓ) {α : ℝ} (hα : 0<α) : IsUnit (compressOp p ℓ α) := by
  set T := compressOp p ℓ α
  have hm : 0 < min (blockConst p ℓ α) 1 := lt_min (block_const_pos p hl hα) one_pos
  have co : IsCoercive ((innerSL ℝ : Ambient →L[ℝ] Ambient →L[ℝ] ℝ).comp T) := by
    refine ⟨_, hm, fun u => ?_⟩
    have := compress_lower p ℓ hl hα u
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    nlinarith [norm_nonneg u]
  set e := co.continuousLinearEquivOfBilin
  have he : (e : Ambient →L[ℝ] Ambient)=T := by
    ext1 v
    refine ext_inner_right ℝ fun w => ?_
    rw [ContinuousLinearEquiv.coe_coe, IsCoercive.continuousLinearEquivOfBilin_apply]; rfl
  exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ _).symm e, he⟩

end Operator

section Value
variable (p : 0<ν)

/-- `√w/2∈L²(dk)`. -/
def halfWeight : LW := (1/2:ℝ) • (slab_weight_sqrt_mem p).toLp _

/-- The linear part `r=(0,0,√w/2,-√w/2)`. -/
def linearVec : Ambient :=
  WithLp.toLp 2 (WithLp.toLp 2 (0,0),WithLp.toLp 2 (halfWeight p,-halfWeight p))

/-- The constant part `c=∫w/2`. -/
def constPart : ℝ := ∫ k, slabWeight ν k/2 ∂waveLaw

/-- `F_α(u)=⟨M_αu,u⟩-2⟨r,u⟩+c` on the ambient space. -/
def ambientForm (ℓ α : ℝ) (u : Ambient) : ℝ :=
  ⟪blockOp p ℓ α u,u⟫_ℝ-2*⟪linearVec p,u⟫_ℝ+constPart (ν:=ν)

theorem ambient_form_continuous (ℓ α : ℝ) : Continuous (ambientForm p ℓ α) := by
  unfold ambientForm
  exact (((blockOp p ℓ α).continuous.inner continuous_id).sub
    (continuous_const.mul (continuous_const.inner continuous_id))).add continuous_const

theorem half_weight_ae : ⇑(halfWeight p) =ᵐ[waveLaw] fun k => Real.sqrt (slabWeight ν k)/2 := by
  unfold halfWeight
  filter_upwards [Lp.coeFn_smul (1/2:ℝ) ((slab_weight_sqrt_mem p).toLp _),
    (slab_weight_sqrt_mem p).coeFn_toLp] with k a b
  rw [a, Pi.smul_apply, b, smul_eq_mul]; ring

include p in
theorem slab_weight_integrable : Integrable (slabWeight ν) waveLaw :=
  (integrable_const (1/ν)).mono' (slab_weight_measurable ν).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (slab_weight_nonneg p k)]
      exact (slab_weight_le p k).trans (exit_speed_le p k))

/-- The weighted square of a trace, in Hilbert form. -/
theorem trace_square {a : SlabWave → ℝ} (ha : TraceL2 ν a) (s : ℝ) :
    (∫ k, slabWeight ν k*(a k-s/2)^2 ∂waveLaw)=
      ⟪(weighted_trace_mem p ha).toLp _,(weighted_trace_mem p ha).toLp _⟫_ℝ-
        2*(s*⟪halfWeight p,(weighted_trace_mem p ha).toLp _⟫_ℝ)+
        s^2*∫ k, slabWeight ν k/4 ∂waveLaw := by
  have m := weighted_trace_mem p ha
  have i1 : Integrable (fun k => slabWeight ν k*a k*a k) waveLaw :=
    traceL2_mul ha ha (slab_weight_measurable ν) (slab_weight_abs p)
  have i2 : Integrable (fun k => slabWeight ν k*1*a k) waveLaw :=
    traceL2_mul (traceL2_const p 1) ha (slab_weight_measurable ν) (slab_weight_abs p)
  have i3 := slab_weight_integrable p
  rw [inner_toLp_any]
  have e2 : ⟪halfWeight p,(weighted_trace_mem p ha).toLp _⟫_ℝ=∫ k, slabWeight ν k*1*a k/2 ∂waveLaw := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [half_weight_ae p, (weighted_trace_mem p ha).coeFn_toLp] with k x y
    rw [x, y]
    change Real.sqrt (slabWeight ν k)*a k*(Real.sqrt (slabWeight ν k)/2)=_
    have := Real.mul_self_sqrt (slab_weight_nonneg p k)
    linear_combination (a k/2)*this
  have sq : ∀ k, Real.sqrt (slabWeight ν k)*a k*(Real.sqrt (slabWeight ν k)*a k)=
      slabWeight ν k*a k*a k := fun k => by
    have := Real.mul_self_sqrt (slab_weight_nonneg p k)
    linear_combination (a k)^2*this
  have hA : Integrable (fun k => Real.sqrt (slabWeight ν k)*a k*(Real.sqrt (slabWeight ν k)*a k))
      waveLaw := i1.congr (Filter.Eventually.of_forall fun k => (sq k).symm)
  have hB : Integrable (fun k => 2*(s*(slabWeight ν k*1*a k/2))) waveLaw :=
    ((i2.div_const 2).const_mul _).const_mul _
  have hC : Integrable (fun k => s^2*(slabWeight ν k/4)) waveLaw := (i3.div_const 4).const_mul _
  have pt : (fun k => slabWeight ν k*(a k-s/2)^2)=fun k =>
      Real.sqrt (slabWeight ν k)*a k*(Real.sqrt (slabWeight ν k)*a k)-
        2*(s*(slabWeight ν k*1*a k/2))+s^2*(slabWeight ν k/4) := by
    funext k; rw [sq k]; ring
  have hAB : Integrable (fun k => Real.sqrt (slabWeight ν k)*a k*(Real.sqrt (slabWeight ν k)*a k)-
      2*(s*(slabWeight ν k*1*a k/2))) waveLaw := hA.sub hB
  rw [e2, pt, integral_add hAB hC, integral_sub hA hB, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_div]

/-- The functional (256) is `F_α` at the embedded state. -/
theorem primal_form_embed {ℓ α : ℝ} (hl : 0<ℓ) (hα : 0<α) (E : GraphState ν) :
    primalForm p ℓ hα E=ambientForm p ℓ α (E.embed p) := by
  unfold ambientForm
  rw [block_inner, ambient_inner, resolvent_fun_eq p hα]
  have t1 := trace_square p (E.toPrimitiveState.left_traceL2 p) 1
  have t2 := trace_square p (E.toPrimitiveState.right_traceL2 p) (-1)
  have c4 : constPart (ν:=ν)=(∫ k, slabWeight ν k/4 ∂waveLaw)+∫ k, slabWeight ν k/4 ∂waveLaw := by
    unfold constPart; rw [integral_div, integral_div]; ring
  have g : E.grad ℓ=ℓ⁻¹ • E.vgrad := rfl
  have hl0 : ℓ ≠ 0 := hl.ne'
  unfold primalForm
  rw [g, map_smul, inner_smul_left, inner_smul_right, c4]
  have r1 : (fun k => E.right k+1/2)=fun k => E.right k- -1/2 := by funext k; ring
  have e1 : (∫ k, slabWeight ν k*(E.right k+1/2)^2 ∂waveLaw)=
      ∫ k, slabWeight ν k*(E.right k- -1/2)^2 ∂waveLaw := by
    congr 1; funext k; ring
  rw [e1, show (1:ℝ)/2=1/2 from rfl] at *
  have e0 : (∫ k, slabWeight ν k*(E.left k-1/2)^2 ∂waveLaw)=
      ∫ k, slabWeight ν k*(E.left k-1/2)^2 ∂waveLaw := rfl
  rw [t1, t2]
  simp only [conj_trivial]
  change _=ℓ*⟪shiftedCollision p α E.vec,E.vec⟫_ℝ+ℓ⁻¹*⟪realResolvent p hα E.vgrad,E.vgrad⟫_ℝ+
    ⟪E.toPrimitiveState.leftVec p,E.toPrimitiveState.leftVec p⟫_ℝ+
    ⟪E.toPrimitiveState.rightVec p,E.toPrimitiveState.rightVec p⟫_ℝ-
    2*(⟪(0:HR),E.vec⟫_ℝ+⟪(0:HR),E.vgrad⟫_ℝ+⟪halfWeight p,E.toPrimitiveState.leftVec p⟫_ℝ+
      ⟪-halfWeight p,E.toPrimitiveState.rightVec p⟫_ℝ)+_
  rw [inner_zero_left, inner_zero_left, inner_neg_left, shifted_symm,
    real_inner_comm (realResolvent p hα _), resolvent_symm]
  unfold PrimitiveState.leftVec PrimitiveState.rightVec
  field_simp
  ring

/-- `c-⟨Pr,T_α^{-1}Pr⟩`. -/
def primalValue (ℓ α : ℝ) : ℝ :=
  constPart (ν:=ν)-⟪projS p (linearVec p),Ring.inverse (compressOp p ℓ α) (projS p (linearVec p))⟫_ℝ

theorem proj_mem (x : Ambient) : projS p x ∈ graphClosure p :=
  Submodule.starProjection_apply_mem _ _

theorem proj_self {x : Ambient} (hx : x ∈ graphClosure p) : projS p x=x :=
  Submodule.starProjection_eq_self_iff.2 hx

theorem proj_idem (x : Ambient) : projS p (projS p x)=projS p x := proj_self p (proj_mem p x)

/-- **The minimum on the closed graph space.** -/
theorem closure_minimum {ℓ α : ℝ} (hl : 0<ℓ) (hα : 0<α) :
    ∃ u ∈ graphClosure p, ambientForm p ℓ α u=primalValue p ℓ α ∧
      ∀ v ∈ graphClosure p, ambientForm p ℓ α u ≤ ambientForm p ℓ α v := by
  have hT : compressOp p ℓ α*Ring.inverse (compressOp p ℓ α)=1 :=
    Ring.mul_inverse_cancel _ (compress_isUnit p ℓ hl hα)
  obtain ⟨u, hu⟩ : ∃ u, u=Ring.inverse (compressOp p ℓ α) (projS p (linearVec p)) := ⟨_, rfl⟩
  have Tu : compressOp p ℓ α u=projS p (linearVec p) := by
    rw [hu, ← ContinuousLinearMap.mul_apply, hT, ContinuousLinearMap.one_apply]
  have Tu' : projS p (blockOp p ℓ α (projS p u))+(u-projS p u)=projS p (linearVec p) := by
    rw [← Tu]
    simp only [compressOp, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
  have PMPu : projS p (blockOp p ℓ α (projS p u))=projS p (linearVec p) := by
    have := congrArg (projS p) Tu'
    rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub, proj_idem, proj_idem, sub_self,
      add_zero, proj_idem] at this
    exact this
  have uS : projS p u=u := by
    rw [PMPu] at Tu'
    have : u-projS p u=0 := by simpa using Tu'
    exact (sub_eq_zero.1 this).symm
  have umem : u ∈ graphClosure p := by rw [← uS]; exact proj_mem p u
  have PMu : projS p (blockOp p ℓ α u)=projS p (linearVec p) := by rw [← PMPu, uS]
  have orth : ∀ w ∈ graphClosure p, ⟪blockOp p ℓ α u-linearVec p,w⟫_ℝ=0 := by
    intro w hw
    rw [← proj_self p hw, ← proj_symm, ContinuousLinearMap.map_sub, PMu, sub_self, inner_zero_left]
  have val : primalValue p ℓ α=constPart (ν:=ν)-⟪projS p (linearVec p),u⟫_ℝ := by
    unfold primalValue; rw [hu]
  refine ⟨u, umem, ?_, fun v hv => ?_⟩
  · unfold ambientForm
    rw [val]
    have a1 : ⟪blockOp p ℓ α u,u⟫_ℝ=⟪projS p (linearVec p),u⟫_ℝ := by
      calc ⟪blockOp p ℓ α u,u⟫_ℝ=⟪blockOp p ℓ α u,projS p u⟫_ℝ := by rw [uS]
        _ = _ := by rw [← proj_symm, PMu]
    have a2 : ⟪linearVec p,u⟫_ℝ=⟪projS p (linearVec p),u⟫_ℝ := by
      calc ⟪linearVec p,u⟫_ℝ=⟪linearVec p,projS p u⟫_ℝ := by rw [uS]
        _ = _ := (proj_symm p _ _).symm
    rw [a1, a2]; ring
  · unfold ambientForm
    have w := Submodule.sub_mem _ hv umem
    have o : ⟪blockOp p ℓ α u-linearVec p,v-u⟫_ℝ=0 := orth _ w
    have pos := block_lower p ℓ hl hα (v-u)
    have hm := block_const_pos p hl hα
    have sym : ⟪blockOp p ℓ α u,v⟫_ℝ=⟪blockOp p ℓ α v,u⟫_ℝ := by
      rw [block_symm p ℓ hα, real_inner_comm]
    have ex : ⟪blockOp p ℓ α (v-u),v-u⟫_ℝ=⟪blockOp p ℓ α v,v⟫_ℝ-2*⟪blockOp p ℓ α u,v⟫_ℝ+
        ⟪blockOp p ℓ α u,u⟫_ℝ := by
      rw [ContinuousLinearMap.map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← sym]
      ring
    have o' : ⟪blockOp p ℓ α u,v⟫_ℝ-⟪blockOp p ℓ α u,u⟫_ℝ-(⟪linearVec p,v⟫_ℝ-⟪linearVec p,u⟫_ℝ)=0 := by
      rw [← inner_sub_right, ← inner_sub_right, ← inner_sub_left]; exact o
    have sq := mul_nonneg hm.le (sq_nonneg ‖v-u‖)
    linarith

theorem graph_closure_coe : (graphClosure p : Set Ambient)=closure (graphRange p : Set Ambient) :=
  Submodule.topologicalClosure_coe _

/-- **`inf𝒟_α=c-⟨Pr,T_α^{-1}Pr⟩`.** -/
theorem primal_width_value {ℓ α : ℝ} (hl : 0<ℓ) (hα : 0<α) :
    primalWidth p ℓ hα=primalValue p ℓ α := by
  obtain ⟨u, umem, uval, umin⟩ := closure_minimum p hl hα
  have low : ∀ E : GraphState ν, primalValue p ℓ α ≤ primalForm p ℓ hα E := by
    intro E
    rw [primal_form_embed p hl hα, ← uval]
    exact umin _ (Submodule.le_topologicalClosure _ ⟨E, rfl⟩)
  haveI : Nonempty (GraphState ν) := ⟨GraphState.zero⟩
  unfold primalWidth
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (le_ciInf low)
  have open_set : IsOpen (ambientForm p ℓ α ⁻¹' Iio (primalValue p ℓ α+ε)) :=
    isOpen_Iio.preimage (ambient_form_continuous p ℓ α)
  have hu : u ∈ ambientForm p ℓ α ⁻¹' Iio (primalValue p ℓ α+ε) := by
    simp only [mem_preimage, mem_Iio, uval]; linarith
  have cl : u ∈ closure (graphRange p : Set Ambient) := by rw [← graph_closure_coe]; exact umem
  obtain ⟨_, hv, ⟨E, rfl⟩⟩ := mem_closure_iff_nhds.1 cl _ (open_set.mem_nhds hu)
  have bdd : BddBelow (Set.range fun E : GraphState ν => primalForm p ℓ hα E) :=
    ⟨primalValue p ℓ α, by rintro _ ⟨F, rfl⟩; exact low F⟩
  calc (⨅ E : GraphState ν, primalForm p ℓ hα E) ≤ primalForm p ℓ hα E := ciInf_le bdd E
    _ = ambientForm p ℓ α (E.embed p) := primal_form_embed p hl hα E
    _ < _ := hv

/-- **Real analyticity of `α ↦ min𝒟_α` on `α>0`.** -/
theorem primal_value_analytic (ℓ : ℝ) (hl : 0<ℓ) {α : ℝ} (hα : 0<α) :
    AnalyticAt ℝ (primalValue p ℓ) α := by
  have h : AnalyticAt ℝ Ring.inverse
      ((compress_isUnit p ℓ hl hα).unit : Ambient →L[ℝ] Ambient) := analyticAt_inverse _
  rw [IsUnit.unit_spec] at h
  have inv : AnalyticAt ℝ (fun a => Ring.inverse (compressOp p ℓ a)) α :=
    h.comp (compress_analytic p ℓ hα)
  set x := projS p (linearVec p)
  have ev : AnalyticAt ℝ (fun a => ⟪x,Ring.inverse (compressOp p ℓ a) x⟫_ℝ) α :=
    AnalyticAt.comp (f:=fun a => Ring.inverse (compressOp p ℓ a))
      (((innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ Ambient x)).analyticAt _) inv
  exact analyticAt_const.sub ev

end Value

end
end SlabHeat3D
