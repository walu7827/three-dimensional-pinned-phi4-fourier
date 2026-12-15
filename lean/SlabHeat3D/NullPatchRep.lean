import SlabHeat3D.NullPatch

/-! # M3, pr:gap null space: a differentiable representative on one patch

Paper (proof of Proposition pr:gap): "… project to the first leg and divide
by its positive marginal. Each term on the right is a smooth integral of one
copy of `f^♯`." With charts inside the injectivity radius the projected
identity holds for a.e. first-leg offset; the marginal is positive at the
base point, so `F` agrees a.e. near it with a differentiable function.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Topology Real ContDiff

variable {ν : ℝ}

/-- Testing against all lifted sets detects a function supported in the injectivity ball. -/
theorem ae_zero_of_lift_tests (c : SlabWave) {r : ℝ} (hr : r ≤ π) {D : RealTriple → ℝ}
    (hD : Integrable D) (h0 : ∀ x,r ≤ ‖x‖ → D x=0)
    (h : ∀ E : Set SlabWave,MeasurableSet E → ∫ x,E.indicator 1 (c+torusAngles x)*D x=0) :
    D =ᵐ[volume] 0 := by
  have cont : Continuous (fun x : RealTriple => c+torusAngles x) := by unfold torusAngles; fun_prop
  refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ => hD.integrableOn)
    fun s hs _ => ?_
  have mE : MeasurableSet ((fun x : RealTriple => c+torusAngles x) '' (s ∩ Metric.ball 0 r)) :=
    (hs.inter measurableSet_ball).image_of_continuousOn_injOn cont.continuousOn
      ((lift_injOn c hr).mono inter_subset_right)
  rw [←h _ mE,←integral_indicator hs]
  congr 1
  funext x
  by_cases hx : x ∈ Metric.ball (0:RealTriple) r
  · have e : c+torusAngles x ∈ (fun x : RealTriple => c+torusAngles x) '' (s ∩ Metric.ball 0 r) ↔
        x ∈ s := by
      constructor
      · rintro ⟨y,hy,hyx⟩
        rw [lift_injOn c hr hy.2 hx hyx] at hy
        exact hy.1
      · exact fun h => ⟨x,⟨h,hx⟩,rfl⟩
    by_cases hs' : x ∈ s
    · rw [indicator_of_mem hs',indicator_of_mem (e.2 hs')]; simp
    · rw [indicator_of_notMem hs',indicator_of_notMem (fun m => hs' (e.1 m))]; simp
  · have : D x=0 := h0 x (by simpa using hx)
    simp [this]

theorem chart_center_target {b : FreeWaves} (C : RegularCollisionChart ν b)
    (hb : collisionChart ν b 0=0) : ((0:ℝ),(0:CollisionBase)) ∈ C.e.target ∧
      C.e.symm (0,0)=0 := by
  have e : C.e 0=(0,0) := by
    rw [C.eq]
    simp only [graphPhase,Function.comp_apply,map_zero,hb]
    rfl
  refine ⟨e ▸ C.e.map_source C.center,?_⟩
  rw [←e]
  exact C.e.left_inv C.center

theorem shiftWaves_zero (b : FreeWaves) : shiftWaves b 0=b := by
  simp only [shiftWaves,torusAngles,Prod.fst_zero,Prod.snd_zero,QuotientAddGroup.mk_zero]
  exact Prod.ext (add_zero _) (Prod.ext (add_zero _) (add_zero _))

/-- **The first-leg marginal is positive at the base point.** -/
theorem marginal_pos (p : 0<ν) {b : FreeWaves} (C : RegularCollisionChart ν b)
    (hb : collisionChart ν b 0=0) {K : Set FreeWaves} (hK : IsCompact K)
    (hKs : K ⊆ collisionPatch C) {χ : FreeWaves → ℝ} (hs : Function.support χ ⊆ K)
    (hχ0 : ∀ w,0 ≤ χ w) (hχb : 0<χ b) (hχs : ContDiff ℝ 1 (fun u => χ (shiftWaves b u))) :
    0<kernelInt volume (chartKernel C χ) (fun _ => (1:ℝ)) 0 := by
  obtain ⟨t,sy⟩ := chart_center_target C hb
  have sm := chartKernel_smooth p C hχs hK hKs hs
  have sp := chartKernel_support C hK hKs hs
  unfold kernelInt
  simp only [mul_one]
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x:=0)
    (sm.continuous.comp (Continuous.prodMk_right 0)) ?_
    (fun q => graphTest_nonneg C hχ0 _) ?_
  · refine HasCompactSupport.intro (sp.isCompact.image continuous_snd) fun q hq => ?_
    by_contra n
    exact hq ⟨_,subset_tsupport _ n,rfl⟩
  · change collisionGraphTest C χ (0,0) ≠ 0
    rw [collisionGraphTest,indicator_of_mem t,sy]
    have r := C.regular _ C.center
    have e : graphWave b C.E 0=b := by
      simp only [graphWave,Function.comp_apply,map_zero,shiftWaves_zero]
    rw [e]
    exact (div_pos hχb (abs_pos.2 r)).ne'

theorem compact_of_far {f : RealTriple → ℝ} {r : ℝ} (h : ∀ x,r ≤ ‖x‖ → f x=0) :
    HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall (0:RealTriple) r) fun x hx => h x (by
    simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hx; exact hx.le)

/-- **On one patch `F` agrees a.e. with a differentiable function near the base point.** -/
theorem local_rep_patch (p : 0<ν) {F : SlabWave → ℝ} (hF : Integrable F waveLaw)
    (hFm : StronglyMeasurable F)
    (hnull : ∀ᵐ w ∂(regularResonance ν p : Measure FreeWaves),
      F w.1+F w.2.1-F w.2.2-F (w.1+w.2.1-w.2.2)=0)
    {b : FreeWaves} (hb : collisionChart ν b 0=0) {j₁ j₂ j₃ : Fin 3} {r : ℝ} (r0 : 0<r) (rπ : r ≤ π)
    (C₁ : RegularCollisionChart ν b) (e₁ : C₁.E=slotThird j₁)
    (s₁ : C₁.e.source ⊆ C₁.E ⁻¹' Metric.ball 0 r)
    (C₂ : RegularCollisionChart ν b) (e₂ : C₂.E=slotSecond j₂)
    (s₂ : C₂.e.source ⊆ C₂.E ⁻¹' Metric.ball 0 r)
    (C₃ : RegularCollisionChart ν (swapTriple b)) (e₃ : C₃.E=slotSecond j₃)
    (s₃ : C₃.e.source ⊆ C₃.E ⁻¹' Metric.ball 0 r)
    {K : Set FreeWaves} (hK : IsCompact K) (hK₁ : K ⊆ collisionPatch C₁)
    (hK₂ : K ⊆ collisionPatch C₂) (hK₃ : swapTriple ⁻¹' K ⊆ collisionPatch C₃)
    {χ : FreeWaves → ℝ} (hχ : Continuous χ) (hs : Function.support χ ⊆ K)
    (hr : ∀ w,χ w ∈ Icc (0:ℝ) 1) (hχs : ∀ k,ContDiff ℝ 1 (fun u => χ (shiftWaves k u)))
    (hχb : 0<χ b) :
    ∃ U ∈ 𝓝 (0:RealTriple),IsOpen U ∧ ∃ H : RealTriple → ℝ,DifferentiableOn ℝ H U ∧
      ∀ᵐ x ∂(volume.restrict U),F (b.1+torusAngles x)=H x := by
  have hK₃' : IsCompact (swapTriple ⁻¹' K) := by
    rw [← swap_twice.image_eq_preimage_symm]; exact hK.image swap_cont
  have hs₃ : Function.support (χ ∘ swapTriple) ⊆ swapTriple ⁻¹' K := fun w h => hs h
  have one : Integrable (fun _ : SlabWave => (1:ℝ)) waveLaw := integrable_const _
  set m := kernelInt volume (chartKernel C₁ χ) (fun _ => (1:ℝ))
  set Ψ₁ := kernelInt volume (chartKernel C₁ χ) (fun q => F (b.2.1+torusAngles q.2))
  set Ψ₂ := kernelInt volume (chartKernel C₂ χ) (fun q => F (b.2.2+torusAngles q.2))
  set Ψ₃ := kernelInt volume (chartKernel C₃ (χ ∘ swapTriple))
    (fun q => F ((swapTriple b).2.2+torusAngles q.2))
  have dm : Differentiable ℝ m := chartKernel_differentiable p C₁ hK hK₁ hs (hχs b) (c:=b.2.1) one
  have d₁ : Differentiable ℝ Ψ₁ := chartKernel_differentiable p C₁ hK hK₁ hs (hχs b) hF
  have d₂ : Differentiable ℝ Ψ₂ := chartKernel_differentiable p C₂ hK hK₂ hs (hχs b) hF
  have d₃ : Differentiable ℝ Ψ₃ :=
    chartKernel_differentiable p C₃ hK₃' hK₃ hs₃ (swap_lift hχs _) hF
  have f₁ := chartKernel_far C₁ (fun s z => by rw [e₁]; rfl) s₁
  have f₂ := chartKernel_far C₂ (fun s z => by rw [e₂]; rfl) s₂
  have f₃ := chartKernel_far C₃ (fun s z => by rw [e₃]; rfl) s₃
  have zm (x : RealTriple) (h : r ≤ ‖x‖) : m x=0 := kernelInt_far (f₁ χ h)
  have z₁ (x : RealTriple) (h : r ≤ ‖x‖) : Ψ₁ x=0 := kernelInt_far (f₁ χ h)
  have z₂ (x : RealTriple) (h : r ≤ ‖x‖) : Ψ₂ x=0 := kernelInt_far (f₂ χ h)
  have z₃ (x : RealTriple) (h : r ≤ ‖x‖) : Ψ₃ x=0 := kernelInt_far (f₃ _ h)
  set D := fun x => F (b.1+torusAngles x)*m x+Ψ₁ x-Ψ₂ x-Ψ₃ x
  have i₁ : Integrable Ψ₁ := d₁.continuous.integrable_of_hasCompactSupport (compact_of_far z₁)
  have i₂ : Integrable Ψ₂ := d₂.continuous.integrable_of_hasCompactSupport (compact_of_far z₂)
  have i₃ : Integrable Ψ₃ := d₃.continuous.integrable_of_hasCompactSupport (compact_of_far z₃)
  have iFm : Integrable (fun x => F (b.1+torusAngles x)*m x) := by
    have a := ((lift_locInt hF b.1).integrableOn_isCompact (isCompact_closedBall (0:RealTriple) r)
      ).integrable_indicator measurableSet_closedBall
    obtain ⟨M,hM⟩ := dm.continuous.bounded_above_of_compact_support (compact_of_far zm)
    have c := a.bdd_mul (c:=M) dm.continuous.aestronglyMeasurable (Eventually.of_forall hM)
    refine c.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall (0:RealTriple) r
    · simp only [indicator_of_mem hx]; ring
    · simp only [indicator_of_notMem hx,mul_zero]
      simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hx
      rw [zm x hx.le,mul_zero]
  have iD : Integrable D := ((iFm.add i₁).sub i₂).sub i₃
  have hD0 (x : RealTriple) (h : r ≤ ‖x‖) : D x=0 := by
    simp only [D,zm x h,z₁ x h,z₂ x h,z₃ x h]; ring
  have ae := ae_zero_of_lift_tests b.1 rπ iD hD0 fun E hE =>
    patch_identity p hF hFm hnull C₁ e₁ C₂ e₂ C₃ e₃ hK hK₁ hK₂ hK₃ hχ hs hr hχs hE
  have mp := marginal_pos p C₁ hb hK hK₁ hs (fun w => (hr w).1) hχb (hχs b)
  refine ⟨Metric.ball 0 r ∩ {x | 0<m x},inter_mem (Metric.ball_mem_nhds 0 r0)
      (dm.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds mp)),
    Metric.isOpen_ball.inter (isOpen_lt continuous_const dm.continuous),
    fun x => (Ψ₂ x+Ψ₃ x-Ψ₁ x)/m x,
    (by
      have h := ((d₂.add d₃).sub d₁).differentiableOn.mul
        ((dm.differentiableOn (s:=Metric.ball 0 r ∩ {x | 0<m x})).inv
          (fun x (hx : x ∈ Metric.ball 0 r ∩ {x | 0<m x}) => (show 0<m x from hx.2).ne'))
      simpa only [div_eq_mul_inv] using h),?_⟩
  have U : MeasurableSet (Metric.ball (0:RealTriple) r ∩ {x | 0<m x}) :=
    (Metric.isOpen_ball.inter (isOpen_lt continuous_const dm.continuous)).measurableSet
  filter_upwards [ae_restrict_of_ae ae,ae_restrict_mem U] with x hx hU
  have e : F (b.1+torusAngles x)*m x+Ψ₁ x-Ψ₂ x-Ψ₃ x=0 := hx
  rw [eq_div_iff hU.2.ne']
  linarith

end
end SlabHeat3D
