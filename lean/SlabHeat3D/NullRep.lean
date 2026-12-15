import SlabHeat3D.NullKernel
import SlabHeat3D.NullGraphSmooth
import SlabHeat3D.NullSwap

/-! # M3, pr:gap null space: one term of the identity in chart coordinates

Paper (proof of Proposition pr:gap): "Multiply the identity by a smooth
nonnegative cutoff there, project to the first leg … Each term on the right
is a smooth integral of one copy of `f^♯`." In a regular chart whose free
coordinates are the first leg `x` and another leg `y`, a cut-off integral of
`Φ(k₀)F(kᵢ)` becomes `∫ Φ(k₀(x)) Ψ(x) dx` with `Ψ` a kernel integral of one
copy of `F`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Topology Real ContDiff

variable {ν : ℝ} {k : FreeWaves}

abbrev FreeSide := (ℝ × ℝ) × RealTriple

/-- The first leg offset in front. -/
def reorder (v : RealTriple × FreeSide) : CollisionBase := (v.2.1,(v.1,v.2.2))
def unorder (z : CollisionBase) : RealTriple × FreeSide := (z.2.1,(z.1,z.2.2))

def reorderEquiv : (RealTriple × FreeSide) ≃ᵐ CollisionBase :=
  ((MeasurableEquiv.prodAssoc).symm.trans
    ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl _))).trans MeasurableEquiv.prodAssoc

theorem reorderEquiv_apply (v : RealTriple × FreeSide) : reorderEquiv v=reorder v := rfl

theorem reorder_law : MeasurePreserving reorderEquiv volume volume := by
  have a := measurePreserving_prodAssoc (volume : Measure RealTriple) (volume : Measure (ℝ × ℝ))
    (volume : Measure RealTriple)
  have b := (Measure.measurePreserving_swap (μ:=(volume : Measure RealTriple))
    (ν:=(volume : Measure (ℝ × ℝ)))).prod (MeasurePreserving.id (volume : Measure RealTriple))
  have c := measurePreserving_prodAssoc (volume : Measure (ℝ × ℝ)) (volume : Measure RealTriple)
    (volume : Measure RealTriple)
  exact (c.comp b).comp (MeasurePreserving.symm _ a)

/-- The reordered graph test. -/
def chartKernel (C : RegularCollisionChart ν k) (χ : FreeWaves → ℝ) (v : RealTriple × FreeSide) : ℝ :=
  collisionGraphTest C χ (0,reorder v)

theorem chartKernel_smooth (p : 0<ν) (C : RegularCollisionChart ν k) {χ : FreeWaves → ℝ}
    (hχs : ContDiff ℝ 1 (fun u => χ (shiftWaves k u)))
    {K : Set FreeWaves} (hK : IsCompact K) (hKs : K ⊆ collisionPatch C)
    (hs : Function.support χ ⊆ K) : ContDiff ℝ 1 (chartKernel C χ) := by
  have g := graphTest_smooth p C hχs hK hKs hs
  have l : ContDiff ℝ 1 (fun v : RealTriple × FreeSide => ((0:ℝ),reorder v)) := by
    unfold reorder; fun_prop
  exact g.comp l

theorem chartKernel_support (C : RegularCollisionChart ν k) {χ : FreeWaves → ℝ}
    {K : Set FreeWaves} (hK : IsCompact K) (hKs : K ⊆ collisionPatch C)
    (hs : Function.support χ ⊆ K) : HasCompactSupport (chartKernel C χ) := by
  obtain ⟨L,hL,-,hsL⟩ := graphTest_support C hK hKs hs
  refine HasCompactSupport.intro ((hL.image continuous_snd).image
    (show Continuous unorder by unfold unorder; fun_prop)) fun v hv => ?_
  by_contra n
  exact hv ⟨reorder v,⟨_,hsL n,rfl⟩,rfl⟩

theorem lift_locInt_snd {F : SlabWave → ℝ} (hF : Integrable F waveLaw) (c : SlabWave) :
    LocallyIntegrable (fun q : FreeSide => F (c+torusAngles q.2)) volume := by
  intro q₀
  obtain ⟨s,hs,i⟩ := lift_locInt hF c q₀.2
  refine ⟨Metric.ball q₀.1 1 ×ˢ s,prod_mem_nhds (Metric.ball_mem_nhds _ one_pos) hs,?_⟩
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball q₀.1 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have a : Integrable (fun _ : ℝ × ℝ => (1:ℝ)) (volume.restrict (Metric.ball q₀.1 1)) :=
    integrable_const _
  have b := a.mul_prod i
  rw [IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict]
  simpa using b

/-- Real form of the chart integral. -/
theorem chart_integral_re (p : 0<ν) (C : RegularCollisionChart ν k) {K : Set FreeWaves}
    (hK : IsCompact K) (hKs : K ⊆ collisionPatch C) {χ : FreeWaves → ℝ} (hχ : Continuous χ)
    (hs : Function.support χ ⊆ K) (hr : ∀ w,χ w ∈ Icc (0:ℝ) 1) {h : FreeWaves → ℝ}
    (hh : StronglyMeasurable h) :
    collisionAngularVolume.toReal*∫ w,χ w*h w ∂(regularResonance ν p : Measure FreeWaves)=
      ∫ z,collisionGraphTest C χ (0,z)*h (chartPoint C z) := by
  have e := chart_integral p C hK hKs hχ hs hr (h:=fun w => (h w:ℂ))
    (Complex.continuous_ofReal.comp_stronglyMeasurable hh)
  simp only [←Complex.ofReal_mul] at e
  rw [integral_complex_ofReal,integral_complex_ofReal,←Complex.ofReal_mul] at e
  exact_mod_cast e

/-- **One cut-off term of the identity in chart coordinates.** -/
theorem chart_term (p : 0<ν) (C : RegularCollisionChart ν k) {K : Set FreeWaves}
    (hK : IsCompact K) (hKs : K ⊆ collisionPatch C) {χ : FreeWaves → ℝ} (hχ : Continuous χ)
    (hs : Function.support χ ⊆ K) (hr : ∀ w,χ w ∈ Icc (0:ℝ) 1)
    (hχs : ContDiff ℝ 1 (fun u => χ (shiftWaves k u)))
    {L : FreeWaves → SlabWave} (hL : Measurable L) {c : SlabWave}
    (hLc : ∀ z,(0,z) ∈ C.e.target → (chartPoint C z).1=k.1+torusAngles z.2.1 ∧
      L (chartPoint C z)=c+torusAngles z.2.2)
    {F : SlabWave → ℝ} (hF : Integrable F waveLaw) (hFm : StronglyMeasurable F)
    {Φ : SlabWave → ℝ} (hΦ : StronglyMeasurable Φ)
    (hΦl : LocallyIntegrable (fun x => Φ (k.1+torusAngles x)) volume) :
    collisionAngularVolume.toReal*∫ w,χ w*(Φ w.1*F (L w)) ∂(regularResonance ν p : Measure FreeWaves)=
      ∫ x,Φ (k.1+torusAngles x)*kernelInt volume (chartKernel C χ) (fun q => F (c+torusAngles q.2)) x := by
  rw [chart_integral_re p C hK hKs hχ hs hr (h:=fun w => Φ w.1*F (L w))
    ((hΦ.comp_measurable measurable_fst).mul (hFm.comp_measurable hL))]
  have pt (z : CollisionBase) : collisionGraphTest C χ (0,z)*(Φ (chartPoint C z).1*F (L (chartPoint C z)))=
      Φ (k.1+torusAngles z.2.1)*(collisionGraphTest C χ (0,z)*F (c+torusAngles z.2.2)) := by
    by_cases hz : (0,z) ∈ C.e.target
    · rw [(hLc z hz).1,(hLc z hz).2]; ring
    · rw [collisionGraphTest,indicator_of_notMem hz]; simp
  simp_rw [pt]
  rw [←reorder_law.integral_comp reorderEquiv.measurableEmbedding]
  exact (kernel_fubini (chartKernel_smooth p C hχs hK hKs hs) (chartKernel_support C hK hKs hs)
    (lift_locInt_snd hF c) hΦl).2

theorem chart_term_integrable (p : 0<ν) (C : RegularCollisionChart ν k) {K : Set FreeWaves}
    (hK : IsCompact K) (hKs : K ⊆ collisionPatch C) {χ : FreeWaves → ℝ}
    (hs : Function.support χ ⊆ K) (hχs : ContDiff ℝ 1 (fun u => χ (shiftWaves k u)))
    {c : SlabWave} {F : SlabWave → ℝ} (hF : Integrable F waveLaw) {Φ : SlabWave → ℝ}
    (hΦl : LocallyIntegrable (fun x => Φ (k.1+torusAngles x)) volume) :
    Integrable (fun x => Φ (k.1+torusAngles x)*
      kernelInt volume (chartKernel C χ) (fun q => F (c+torusAngles q.2)) x) :=
  kernel_weighted_integrable (chartKernel_smooth p C hχs hK hKs hs)
    (chartKernel_support C hK hKs hs) (lift_locInt_snd hF c) hΦl

theorem chartKernel_differentiable (p : 0<ν) (C : RegularCollisionChart ν k) {K : Set FreeWaves}
    (hK : IsCompact K) (hKs : K ⊆ collisionPatch C) {χ : FreeWaves → ℝ}
    (hs : Function.support χ ⊆ K) (hχs : ContDiff ℝ 1 (fun u => χ (shiftWaves k u)))
    {c : SlabWave} {F : SlabWave → ℝ} (hF : Integrable F waveLaw) :
    Differentiable ℝ (kernelInt volume (chartKernel C χ) (fun q => F (c+torusAngles q.2))) :=
  kernel_differentiable (chartKernel_smooth p C hχs hK hKs hs) (chartKernel_support C hK hKs hs)
    (lift_locInt_snd hF c)

end
end SlabHeat3D
