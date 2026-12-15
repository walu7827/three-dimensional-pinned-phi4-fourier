import SlabHeat3D.NullRep
import SlabHeat3D.WeakMarginalOrder
import SlabHeat3D.ResonanceMarginals

/-! # M3, pr:gap null space: the projected identity on one patch

Paper (proof of Proposition pr:gap): "Multiply the identity by a smooth
nonnegative cutoff there, project to the first leg and divide by its
positive marginal." Three regular charts at one base point give the four
terms of the cut-off identity as functions of the first-leg offset.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Topology Real ContDiff

variable {ν : ℝ}

theorem regular_marginal (p : 0<ν) : ∃ K : ℝ,∀ i : Fin 4,
    (regularResonance ν p : Measure FreeWaves).map (fun k => collisionWaves k i) ≤
      ENNReal.ofReal K • waveLaw := by
  obtain ⟨K,_,b⟩ := resonance_marginals p
  refine ⟨K,fun i => ?_⟩
  have t := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_regular_resonance p) (collision_leg_cont i)
  letI : IsFiniteMeasure (ENNReal.ofReal K • waveLaw) := ⟨by simp⟩
  apply weak_wave_domination t
  filter_upwards [self_mem_nhdsWithin] with η h
  exact b η h i

/-- **Each leg of an integrable wave function is integrable on the regular surface.** -/
theorem leg_integrable (p : 0<ν) {F : SlabWave → ℝ} (hF : Integrable F waveLaw)
    (hFm : StronglyMeasurable F) (i : Fin 4) :
    Integrable (fun w => F (collisionWaves w i)) (regularResonance ν p : Measure FreeWaves) := by
  obtain ⟨K,hK⟩ := regular_marginal p
  have a : Integrable F (ENNReal.ofReal K • waveLaw) := hF.smul_measure ENNReal.ofReal_ne_top
  have b := a.mono_measure (hK i)
  exact (integrable_map_measure hFm.aestronglyMeasurable
    (collision_leg_cont i).measurable.aemeasurable).1 b

theorem lift_injOn (c : SlabWave) {r : ℝ} (hr : r ≤ π) :
    InjOn (fun x : RealTriple => c+torusAngles x) (Metric.ball 0 r) := by
  intro x hx y hy e
  simp only [mem_ball_zero_iff] at hx hy
  have e' : torusAngles x=torusAngles y := add_left_cancel e
  have m (t : ℝ) (h : |t|<r) : t ∈ Ico (-π) (-π+2*π) := by
    rw [abs_lt] at h
    constructor <;> linarith
  have n1 : |x.1|<r := lt_of_le_of_lt (norm_fst_le x) hx
  have n2 : |x.2.1|<r := lt_of_le_of_lt ((norm_fst_le x.2).trans (norm_snd_le x)) hx
  have n3 : |x.2.2|<r := lt_of_le_of_lt ((norm_snd_le x.2).trans (norm_snd_le x)) hx
  have o1 : |y.1|<r := lt_of_le_of_lt (norm_fst_le y) hy
  have o2 : |y.2.1|<r := lt_of_le_of_lt ((norm_fst_le y.2).trans (norm_snd_le y)) hy
  have o3 : |y.2.2|<r := lt_of_le_of_lt ((norm_snd_le y.2).trans (norm_snd_le y)) hy
  simp only [torusAngles,Prod.mk.injEq] at e'
  ext
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (m _ n1) (m _ o1)).1 e'.1
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (m _ n2) (m _ o2)).1 e'.2.1
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (m _ n3) (m _ o3)).1 e'.2.2

/-- The chart kernel vanishes beyond the radius of a small chart. -/
theorem chartKernel_far {k : FreeWaves} (C : RegularCollisionChart ν k)
    (hE : ∀ s z,(C.E (s,z)).1=z.2.1) {r : ℝ} (hsrc : C.e.source ⊆ C.E ⁻¹' Metric.ball 0 r)
    (χ : FreeWaves → ℝ) {x : RealTriple} (hx : r ≤ ‖x‖) (q : FreeSide) :
    chartKernel C χ (x,q)=0 := by
  unfold chartKernel collisionGraphTest
  apply indicator_of_notMem
  intro h
  have s := hsrc (C.e.map_target h)
  have q' := chart_symm_snd C h
  simp only [mem_preimage,mem_ball_zero_iff] at s
  have e : (C.E (C.e.symm (0,reorder (x,q)))).1=x := by
    rw [show C.e.symm (0,reorder (x,q))=((C.e.symm (0,reorder (x,q))).1,reorder (x,q)) from
      Prod.ext rfl q',hE]
    rfl
  have := norm_fst_le (C.E (C.e.symm (0,reorder (x,q))))
  rw [e] at this
  linarith

theorem kernelInt_far {G : RealTriple × FreeSide → ℝ} {g : FreeSide → ℝ} {x : RealTriple}
    (h : ∀ q,G (x,q)=0) : kernelInt volume G g x=0 := by
  simp [kernelInt,h]

theorem swap_shift (k : FreeWaves) (u : WaveOffsets) :
    swapTriple (shiftWaves k u)=shiftWaves (swapTriple k) (u.1,u.2.1,u.1+u.2.1-u.2.2) := by
  simp only [swapTriple,shiftWaves,torusAngles_add,show ∀ a b : RealTriple,
    torusAngles (a-b)=torusAngles a-torusAngles b from fun a b => by simp [torusAngles]]
  ext <;> simp <;> abel

theorem swap_lift {χ : FreeWaves → ℝ} (hχs : ∀ k,ContDiff ℝ 1 (fun u => χ (shiftWaves k u)))
    (k : FreeWaves) : ContDiff ℝ 1 (fun u => (χ ∘ swapTriple) (shiftWaves k u)) := by
  simp only [Function.comp_apply,swap_shift]
  exact (hχs _).comp (by fun_prop)

/-- The first-leg data of a slot-in-third chart. -/
theorem third_legs {b : FreeWaves} {j : Fin 3} (C : RegularCollisionChart ν b) (e : C.E=slotThird j)
    (z : CollisionBase) (h : (0,z) ∈ C.e.target) :
    (chartPoint C z).1=b.1+torusAngles z.2.1 ∧ (chartPoint C z).2.1=b.2.1+torusAngles z.2.2 := by
  rw [chartPoint_third e h]; exact ⟨rfl,rfl⟩

theorem second_legs {b : FreeWaves} {j : Fin 3} (C : RegularCollisionChart ν b) (e : C.E=slotSecond j)
    (z : CollisionBase) (h : (0,z) ∈ C.e.target) :
    (chartPoint C z).1=b.1+torusAngles z.2.1 ∧ (chartPoint C z).2.2=b.2.2+torusAngles z.2.2 := by
  rw [chartPoint_second e h]; exact ⟨rfl,rfl⟩

theorem int4 {X : Type*} [MeasurableSpace X] {μ : Measure X} {f₀ f₁ f₂ f₃ : X → ℝ}
    (h₀ : Integrable f₀ μ) (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ x,(f₀ x+f₁ x-f₂ x-f₃ x) ∂μ=∫ x,f₀ x ∂μ+∫ x,f₁ x ∂μ-∫ x,f₂ x ∂μ-∫ x,f₃ x ∂μ := by
  rw [integral_sub (by exact (h₀.add h₁).sub h₂ : Integrable (fun x => f₀ x+f₁ x-f₂ x) μ) h₃,
    integral_sub (by exact h₀.add h₁ : Integrable (fun x => f₀ x+f₁ x) μ) h₂,integral_add h₀ h₁]

/-- **The cut-off identity projected to the first leg.** -/
theorem patch_identity (p : 0<ν) {F : SlabWave → ℝ} (hF : Integrable F waveLaw)
    (hFm : StronglyMeasurable F)
    (hnull : ∀ᵐ w ∂(regularResonance ν p : Measure FreeWaves),
      F w.1+F w.2.1-F w.2.2-F (w.1+w.2.1-w.2.2)=0)
    {b : FreeWaves} {j₁ j₂ j₃ : Fin 3}
    (C₁ : RegularCollisionChart ν b) (e₁ : C₁.E=slotThird j₁)
    (C₂ : RegularCollisionChart ν b) (e₂ : C₂.E=slotSecond j₂)
    (C₃ : RegularCollisionChart ν (swapTriple b)) (e₃ : C₃.E=slotSecond j₃)
    {K : Set FreeWaves} (hK : IsCompact K) (hK₁ : K ⊆ collisionPatch C₁)
    (hK₂ : K ⊆ collisionPatch C₂) (hK₃ : swapTriple ⁻¹' K ⊆ collisionPatch C₃)
    {χ : FreeWaves → ℝ} (hχ : Continuous χ) (hs : Function.support χ ⊆ K)
    (hr : ∀ w,χ w ∈ Icc (0:ℝ) 1) (hχs : ∀ k,ContDiff ℝ 1 (fun u => χ (shiftWaves k u)))
    {E : Set SlabWave} (hE : MeasurableSet E) :
    ∫ x,E.indicator 1 (b.1+torusAngles x)*
      (F (b.1+torusAngles x)*kernelInt volume (chartKernel C₁ χ) (fun _ => (1:ℝ)) x+
        kernelInt volume (chartKernel C₁ χ) (fun q => F (b.2.1+torusAngles q.2)) x-
        kernelInt volume (chartKernel C₂ χ) (fun q => F (b.2.2+torusAngles q.2)) x-
        kernelInt volume (chartKernel C₃ (χ ∘ swapTriple))
          (fun q => F ((swapTriple b).2.2+torusAngles q.2)) x)=0 := by
  set ρ := (regularResonance ν p : Measure FreeWaves)
  set φ : SlabWave → ℝ := E.indicator 1
  have hφ : StronglyMeasurable φ := (measurable_one.indicator hE).stronglyMeasurable
  have hφb (a : SlabWave) : ‖φ a‖ ≤ 1 := by
    simp only [φ,Set.indicator]; split_ifs <;> simp
  have pre : MeasurableSet ((fun x : RealTriple => b.1+torusAngles x) ⁻¹' E) :=
    hE.preimage (by unfold torusAngles; fun_prop)
  have lφ : LocallyIntegrable (fun x : RealTriple => φ (b.1+torusAngles x)) volume := by
    have := (locallyIntegrable_const (1:ℝ) (μ:=(volume : Measure RealTriple))).indicator pre
    exact this
  have lφF : LocallyIntegrable (fun x : RealTriple => φ (b.1+torusAngles x)*F (b.1+torusAngles x))
      volume := by
    have := (lift_locInt hF b.1).indicator pre
    refine this.congr (Eventually.of_forall fun x => ?_)
    by_cases h : b.1+torusAngles x ∈ E <;> simp [φ,Set.indicator,h]
  have hK₃' : IsCompact (swapTriple ⁻¹' K) := by
    rw [← swap_twice.image_eq_preimage_symm]; exact hK.image swap_cont
  have hs₃ : Function.support (χ ∘ swapTriple) ⊆ swapTriple ⁻¹' K := fun w h => hs h
  have one : Integrable (fun _ : SlabWave => (1:ℝ)) waveLaw := integrable_const _
  -- the four cut-off terms
  have T₀ := chart_term p C₁ hK hK₁ hχ hs hr (hχs b) (L:=fun w => w.2.1) (c:=b.2.1)
    measurable_snd.fst (fun z h => third_legs C₁ e₁ z h) one stronglyMeasurable_const
    (Φ:=fun a => φ a*F a) (hφ.mul hFm) lφF
  have T₁ := chart_term p C₁ hK hK₁ hχ hs hr (hχs b) (L:=fun w => w.2.1) (c:=b.2.1)
    measurable_snd.fst (fun z h => third_legs C₁ e₁ z h) hF hFm hφ lφ
  have T₂ := chart_term p C₂ hK hK₂ hχ hs hr (hχs b) (L:=fun w => w.2.2) (c:=b.2.2)
    measurable_snd.snd (fun z h => second_legs C₂ e₂ z h) hF hFm hφ lφ
  have T₃ := chart_term p C₃ hK₃' hK₃ (hχ.comp swap_cont) hs₃
    (fun w => hr _) (swap_lift hχs _) (L:=fun w => w.2.2) (c:=(swapTriple b).2.2)
    measurable_snd.snd (fun z h => second_legs C₃ e₃ z h) hF hFm hφ lφ
  have A₀ := chart_term_integrable p C₁ hK hK₁ hs (hχs b) (c:=b.2.1) one
    (Φ:=fun a => φ a*F a) lφF
  have A₁ := chart_term_integrable p C₁ hK hK₁ hs (hχs b) (c:=b.2.1) hF lφ
  have A₂ := chart_term_integrable p C₂ hK hK₂ hs (hχs b) (c:=b.2.2) hF lφ
  have A₃ := chart_term_integrable p C₃ hK₃' hK₃ hs₃ (swap_lift hχs _) (c:=(swapTriple b).2.2) hF lφ
  have I (i : Fin 4) : Integrable (fun w => χ w*(φ w.1*F (collisionWaves w i))) ρ := by
    have := (leg_integrable p hF hFm i).bdd_mul (c:=1)
      ((hχ.measurable.mul (hφ.measurable.comp measurable_fst)).aestronglyMeasurable)
      (Eventually.of_forall fun w => by
        rw [norm_mul]
        have a : ‖χ w‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (hr w).1]; exact (hr w).2
        exact mul_le_one₀ a (norm_nonneg _) (hφb _))
    exact this.congr (Eventually.of_forall fun w => by simp only [Function.comp_apply]; ring)
  have sw : ∫ w,(χ ∘ swapTriple) w*(φ w.1*F w.2.2) ∂ρ=
      ∫ w,χ w*(φ w.1*F (collisionWaves w 3)) ∂ρ := by
    have m := swap_resonance_law p
    have emb := (MeasurableEquiv.ofInvolutive _ swap_twice m.measurable).measurableEmbedding
    rw [←m.integral_comp emb]
    congr 1
    funext w
    simp only [Function.comp_apply,MeasurableEquiv.ofInvolutive_apply,swap_twice w]
    rfl
  have z : ∫ w,χ w*(φ w.1*F (collisionWaves w 0))+χ w*(φ w.1*F (collisionWaves w 1))-
      χ w*(φ w.1*F (collisionWaves w 2))-χ w*(φ w.1*F (collisionWaves w 3)) ∂ρ=0 := by
    refine integral_eq_zero_of_ae (hnull.mono fun w h => ?_)
    have e : χ w*(φ w.1*F (collisionWaves w 0))+χ w*(φ w.1*F (collisionWaves w 1))-
      χ w*(φ w.1*F (collisionWaves w 2))-χ w*(φ w.1*F (collisionWaves w 3))=
        χ w*(φ w.1*(F w.1+F w.2.1-F w.2.2-F (w.1+w.2.1-w.2.2))) := by
      simp only [collisionWaves,Matrix.cons_val]; ring
    simp only [Pi.zero_apply]
    rw [e,h]; simp
  have h01 : Integrable (fun w => χ w*(φ w.1*F (collisionWaves w 0))+
      χ w*(φ w.1*F (collisionWaves w 1))) ρ := (I 0).add (I 1)
  have h012 : Integrable (fun w => χ w*(φ w.1*F (collisionWaves w 0))+
      χ w*(φ w.1*F (collisionWaves w 1))-χ w*(φ w.1*F (collisionWaves w 2))) ρ := h01.sub (I 2)
  rw [integral_sub h012 (I 3),integral_sub h01 (I 2),integral_add (I 0) (I 1)] at z
  have z' := congrArg (fun t => collisionAngularVolume.toReal*t) z
  simp only [mul_zero,mul_sub,mul_add] at z'
  rw [←sw] at z'
  have T₀' : collisionAngularVolume.toReal*∫ w,χ w*(φ w.1*F (collisionWaves w 0)) ∂ρ=
      ∫ x,φ (b.1+torusAngles x)*F (b.1+torusAngles x)*
        kernelInt volume (chartKernel C₁ χ) (fun _ => (1:ℝ)) x := by
    rw [←T₀]; congr 2; funext w; simp only [collisionWaves,Matrix.cons_val]; ring
  rw [T₀',show (fun w => χ w*(φ w.1*F (collisionWaves w 1)))=fun w => χ w*(φ w.1*F w.2.1) from rfl,
    show (fun w => χ w*(φ w.1*F (collisionWaves w 2)))=fun w => χ w*(φ w.1*F w.2.2) from rfl,
    T₁,T₂,T₃] at z'
  have A₀' : Integrable (fun x => φ (b.1+torusAngles x)*F (b.1+torusAngles x)*
      kernelInt volume (chartKernel C₁ χ) (fun _ => (1:ℝ)) x) := A₀
  rw [←z',←int4 A₀' A₁ A₂ A₃]
  congr 1
  funext x
  rw [show (swapTriple b).1=b.1 from rfl]
  ring

end
end SlabHeat3D
