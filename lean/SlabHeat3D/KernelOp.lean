import SlabHeat3D.ZeroFibre

/-! # M3, Lemma le:return-positive: integral operators with continuous kernels

Paper (proof of Lemma le:return-positive): "Hence the cross part is a
Riemann sum of a continuous kernel." On the wave torus an operator with a
continuous kernel `k(x,y)` acts by `F ↦ ∫k(·,y)F(y)dy`; it is bounded by
`sup|k|` and depends linearly and continuously on `k`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology Finset
open scoped Real Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

local notation "H" => Lp ℂ 2 waveLaw
local notation "KS" => C(SlabWave × SlabWave,ℂ)

variable {ν : ℝ}

/-- `∫|F| ≤ ‖F‖₂` on the probability space. -/
theorem l1_le_l2 (F : H) : ∫ y,‖F y‖ ∂waveLaw ≤ ‖F‖ := by
  have m := (Lp.aestronglyMeasurable F)
  rw [integral_norm_eq_lintegral_enorm m,← eLpNorm_one_eq_lintegral_enorm,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top F) (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) m)

theorem l2_integrable (F : H) : Integrable (fun y => F y) waveLaw :=
  (Lp.memLp F).integrable (by norm_num)

/-- `x ↦ ∫ k(x,y)F(y)dy`. -/
def kernelFun (k : KS) (F : H) (x : SlabWave) : ℂ := ∫ y,k (x,y)*F y ∂waveLaw

theorem kernelFun_integrable (k : KS) (F : H) (x : SlabWave) : Integrable (fun y => k (x,y)*F y) waveLaw :=
  (l2_integrable F).bdd_mul (c:=‖k‖) ((k.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y => k.norm_coe_le_norm _)

theorem kernelFun_cont (k : KS) (F : H) : Continuous (kernelFun k F) := by
  refine continuous_of_dominated (bound:=fun y => ‖k‖*‖F y‖) (fun x => (kernelFun_integrable k F x).1) ?_
    ((l2_integrable F).norm.const_mul _) (Eventually.of_forall fun y => ?_)
  · exact fun x => Eventually.of_forall fun y => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (k.norm_coe_le_norm _) (norm_nonneg _)
  · exact (k.continuous.comp (continuous_id.prodMk continuous_const)).mul continuous_const

theorem kernelFun_le (k : KS) (F : H) (x : SlabWave) : ‖kernelFun k F x‖ ≤ ‖k‖*‖F‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ y,‖k (x,y)*F y‖ ∂waveLaw ≤ ∫ y,‖k‖*‖F y‖ ∂waveLaw := by
        refine integral_mono (kernelFun_integrable k F x).norm ((l2_integrable F).norm.const_mul _) fun y => ?_
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (k.norm_coe_le_norm _) (norm_nonneg _)
    _ = ‖k‖*∫ y,‖F y‖ ∂waveLaw := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (l1_le_l2 F) (norm_nonneg _)

theorem kernelFun_add (k : KS) (F G : H) : kernelFun k (F+G)=fun x => kernelFun k F x+kernelFun k G x := by
  funext x
  unfold kernelFun
  rw [← integral_add (kernelFun_integrable k F x) (kernelFun_integrable k G x)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add F G] with y e
  rw [e,Pi.add_apply,mul_add]

theorem kernelFun_smul (k : KS) (c : ℂ) (F : H) : kernelFun k (c•F)=fun x => c*kernelFun k F x := by
  funext x
  unfold kernelFun
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c F] with y e
  rw [e,Pi.smul_apply,smul_eq_mul]; ring

theorem kernelFun_kadd (k k' : KS) (F : H) : kernelFun (k+k') F=fun x => kernelFun k F x+kernelFun k' F x := by
  funext x
  unfold kernelFun
  rw [← integral_add (kernelFun_integrable k F x) (kernelFun_integrable k' F x)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ContinuousMap.add_apply]; ring

theorem kernelFun_ksmul (c : ℂ) (k : KS) (F : H) : kernelFun (c•k) F=fun x => c*kernelFun k F x := by
  funext x
  unfold kernelFun
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ContinuousMap.smul_apply,smul_eq_mul]; ring

theorem toLp_norm_le {g : SlabWave → ℂ} (hg : Continuous g) {B : ℝ} (hB : 0 ≤ B) (h : ∀ x,‖g x‖ ≤ B) :
    ‖(memLp_wave hg).toLp g‖ ≤ B := by
  have := Lp.norm_le_of_ae_bound (f:=(memLp_wave hg).toLp g) hB (by
    filter_upwards [(memLp_wave hg).coeFn_toLp] with x e
    rw [e]; exact h x)
  simpa [measureUnivNNReal] using this

/-- **The integral operator of a continuous kernel.** -/
def kOp (k : KS) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun F => (memLp_wave (kernelFun_cont k F)).toLp _
      map_add' := fun F G => by
        rw [← MemLp.toLp_add]
        congr 1
        exact kernelFun_add k F G
      map_smul' := fun c F => by
        rw [RingHom.id_apply,← MemLp.toLp_const_smul]
        congr 1
        rw [kernelFun_smul]; rfl }
    ‖k‖ fun F => toLp_norm_le (kernelFun_cont k F) (by positivity) fun x => kernelFun_le k F x

theorem kOp_apply (k : KS) (F : H) : kOp k F=(memLp_wave (kernelFun_cont k F)).toLp _ := rfl

theorem kOp_norm (k : KS) : ‖kOp k‖ ≤ ‖k‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- The form of `kOp k`. -/
theorem kOp_form (k : KS) {h : SlabWave → ℂ} (hh : Continuous h) (F : H) :
    ⟪(memLp_wave (Complex.continuous_conj.comp hh)).toLp _,kOp k F⟫_ℂ=∫ x,h x*kernelFun k F x ∂waveLaw := by
  rw [inner_cont_form hh]
  apply integral_congr_ae
  filter_upwards [(memLp_wave (kernelFun_cont k F)).coeFn_toLp] with x e
  rw [kOp_apply,e]

/-- **The kernel operator depends linearly and continuously on the kernel.** -/
def kOpL : KS →L[ℂ] H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := kOp
      map_add' := fun k k' => by
        ext1 F
        rw [ContinuousLinearMap.add_apply,kOp_apply,kOp_apply,kOp_apply,← MemLp.toLp_add]
        congr 1
        exact kernelFun_kadd k k' F
      map_smul' := fun c k => by
        ext1 F
        rw [RingHom.id_apply,ContinuousLinearMap.smul_apply,kOp_apply,kOp_apply,← MemLp.toLp_const_smul]
        congr 1
        rw [kernelFun_ksmul]; rfl }
    1 fun k => by rw [one_mul]; exact kOp_norm k

theorem kOpL_apply (k : KS) : kOpL k=kOp k := rfl

/-! ## The kernels of the cross operators -/

theorem wrefl_wrefl (r : Bool) (x : SlabWave) : wrefl r (wrefl r x)=x := by
  cases r <;> simp [wrefl]

theorem integral_wrefl (r : Bool) (F : SlabWave → ℂ) : ∫ x,F (wrefl r x) ∂waveLaw=∫ x,F x ∂waveLaw := by
  cases r
  · rfl
  · simp only [wrefl,if_true]
    exact (show MeasurePreserving (MeasurableEquiv.neg SlabWave) waveLaw waveLaw from
      wave_neg_preserving).integral_comp' F

/-- The four-leg form with the free leg integrated out. -/
theorem fourLeg_conv {G₀ G₁ G₂ G₃ : SlabWave → ℂ} (h₀ : Continuous G₀) (h₁ : Continuous G₁)
    (h₂ : Continuous G₂) (h₃ : Continuous G₃) :
    fourLeg G₀ G₁ G₂ G₃=∫ x,∫ y,G₀ x*G₁ y*wconv G₂ G₃ (x+y) ∂waveLaw ∂waveLaw := by
  unfold fourLeg freeLaw
  have c : Continuous (fun k : FreeWaves => G₀ k.1*G₁ k.2.1*G₂ k.2.2*G₃ (k.1+k.2.1-k.2.2)) := by
    have := (h₃.comp ((continuous_fst.add continuous_snd.fst).sub continuous_snd.snd))
    exact (((h₀.comp continuous_fst).mul (h₁.comp continuous_snd.fst)).mul (h₂.comp continuous_snd.snd)).mul this
  rw [integral_prod _ (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have c2 : Continuous (fun v : SlabWave × SlabWave => G₀ x*G₁ v.1*G₂ v.2*G₃ (x+v.1-v.2)) :=
    (((continuous_const.mul (h₁.comp continuous_fst)).mul (h₂.comp continuous_snd))).mul
      (h₃.comp ((continuous_const.add continuous_fst).sub continuous_snd))
  dsimp only
  rw [integral_prod _ (c2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  unfold wconv
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  ring_nf

/-- The kernel of `R^{rl} crossOpC(α,β,φ,ψ) R^{rr}`. -/
def crossK (rl rr : Bool) (α β Φ : C(SlabWave,ℂ)) : KS :=
  ⟨fun z => α (wrefl rl z.1)*Φ (wrefl rl z.1+wrefl rr z.2)*β (wrefl rr z.2),by
    have a := (wrefl_cont rl).comp (continuous_fst (X:=SlabWave) (Y:=SlabWave))
    have b := (wrefl_cont rr).comp (continuous_snd (X:=SlabWave) (Y:=SlabWave))
    exact ((α.continuous.comp a).mul (Φ.continuous.comp (a.add b))).mul (β.continuous.comp b)⟩

/-- The convolution `φ⋆ψ` as a continuous map. -/
def convC (φ ψ : C(SlabWave,ℂ)) : C(SlabWave,ℂ) := ⟨wconv φ ψ,wconv_cont φ.continuous ψ.continuous⟩

theorem kernelFun_toLp (k : KS) {f : SlabWave → ℂ} (hf : Continuous f) (x : SlabWave) :
    kernelFun k ((memLp_wave hf).toLp f) x=∫ y,k (x,y)*f y ∂waveLaw := by
  unfold kernelFun
  refine integral_congr_ae ?_
  filter_upwards [(memLp_wave hf).coeFn_toLp] with y e
  rw [e]

/-- **The cross operator with reflections is a continuous-kernel operator.** -/
theorem cross_kOp (rl rr : Bool) (α β φ ψ : C(SlabWave,ℂ)) :
    reflOp rl*crossOpC α β φ ψ*reflOp rr=kOp (crossK rl rr α β (convC φ ψ)) := by
  rw [← sub_eq_zero]
  apply op_zero_of_forms
  intro h f hh hf
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,sub_eq_zero,← pairOp_form rl rr α β φ ψ hh hf,
    kOp_form _ hh,fourLeg_conv (G₀:=fun y => α y*h (wrefl rl y)) (G₁:=fun y => β y*f (wrefl rr y))
      (α.continuous.mul (hh.comp (wrefl_cont rl))) (β.continuous.mul (hf.comp (wrefl_cont rr)))
      φ.continuous ψ.continuous]
  simp only [kernelFun_toLp _ hf]
  rw [← integral_wrefl rl]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_wrefl rr,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [crossK,convC,ContinuousMap.coe_mk,wrefl_wrefl]
  ring

theorem inner_L2_form (G X : H) : ⟪G,X⟫_ℂ=∫ x,conj (G x)*X x ∂waveLaw := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [RCLike.inner_apply]; ring

/-- The form of a continuous multiplication on `L²`. -/
theorem waveMul_L2_form {m : SlabWave → ℂ} (hm : Continuous m) (G F : H) :
    ⟪G,waveMul hm F⟫_ℂ=∫ x,conj (G x)*(m x*F x) ∂waveLaw := by
  rw [inner_L2_form]
  refine integral_congr_ae ?_
  filter_upwards [waveMul_ae hm F] with x e
  rw [e]

/-- The form of a kernel operator on `L²`. -/
theorem kOp_L2_form (k : KS) (G F : H) : ⟪G,kOp k F⟫_ℂ=∫ x,conj (G x)*kernelFun k F x ∂waveLaw := by
  rw [inner_L2_form]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_wave (kernelFun_cont k F)).coeFn_toLp] with x e
  rw [kOp_apply,e]

/-- The kernel of a basic operator with reflections. -/
def atomK (p : 0<ν) (u : ℝ) (rl rr a b c d : Bool) : KS :=
  crossK rl rr (testedC p a false u) (testedC p b false u) (convC (freeC p c false u) (freeC p d false u))

theorem atom_kOp (p : 0<ν) (u : ℝ) (rl rr a b c d : Bool) :
    reflOp rl*atom p u a b c d*reflOp rr=kOp (atomK p u rl rr a b c d) :=
  cross_kOp rl rr _ _ _ _

/-- **The kernel of the cross part at total momentum zero.** -/
def zeroK (p : 0<ν) (u : ℝ) : KS :=
  (-(9/16):ℂ)•∑ σ : Bool,∑ s₁ : Bool,∑ s₂ : Bool,
    (atomK p u false true (!σ) σ s₁ s₂-atomK p u false false (!σ) (!σ) s₁ s₂-
      atomK p u true true σ σ s₁ s₂+atomK p u true false σ (!σ) s₁ s₂)

theorem zeroCross_kOp (p : 0<ν) (u : ℝ) : zeroCross p u=kOp (zeroK p u) := by
  rw [← kOpL_apply]
  unfold zeroK
  simp only [map_smul,map_sum,map_add,map_sub,kOpL_apply,← atom_kOp]
  unfold zeroCross reflOp
  simp only [if_true,Bool.false_eq_true,if_false,one_mul,mul_one]
