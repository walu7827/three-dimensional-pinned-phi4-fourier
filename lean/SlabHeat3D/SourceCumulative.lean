import SlabHeat3D.SourceHitIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem swap_source {ν : ℝ} (hν : 0<ν) (ℓ : ℝ)
    {μ : Measure ℝ} [SFinite μ] {w : ℝ → ℂ} (iw : Integrable w μ)
    {f : PacketPoint → ℂ} (c : Continuous f)
    {F : ℝ → ℝ → ℂ} (m : Measurable (Function.uncurry F)) (b : ∀ z u,‖F z u‖≤1) :
    (∫ z,w z*(∫ q,f (framePoint q)*faceRead ν ℓ (framePoint q).1 (framePoint q).2 false
      (F z) ∂frameLaw) ∂μ)=
    ∫ q,f (framePoint q)*(∫ z,w z*faceRead ν ℓ (framePoint q).1 (framePoint q).2 false
      (F z) ∂μ) ∂frameLaw := by
  obtain ⟨G,h⟩ := packet_symbol_bounded c
  have p : Continuous framePoint := by unfold framePoint; fun_prop
  let X := fun y : ℝ × FrameSpace => framePoint y.2
  have mx : Measurable X := p.measurable.comp measurable_snd
  have u := face_read_measurable hν ℓ mx.fst mx.snd false (F:=fun y => F y.1)
    (m.comp (measurable_fst.fst.prodMk measurable_snd)) (fun _ => b _)
  let H := fun z q => w z*(f (framePoint q)*
    faceRead ν ℓ (framePoint q).1 (framePoint q).2 false (F z))
  have i : Integrable (Function.uncurry H) (μ.prod frameLaw) := by
    refine ((iw.norm.comp_fst frameLaw).mul_const (G*(1/2))).mono'
      ((iw.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (((c.measurable.comp mx).mul u).aestronglyMeasurable)) ?_
    have a : ∀ᵐ y ∂μ.prod frameLaw,y.2.2.1 ∈ Ioo (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (frame_interior.mono fun _ v => v.1)
    filter_upwards [a] with y v
    simp only [Function.uncurry,H,norm_mul]
    have d := h (framePoint y.2) (Ioo_subset_Icc_self v)
    exact mul_le_mul_of_nonneg_left (mul_le_mul d (face_read_bound hν _ _ _ _ (b _))
      (norm_nonneg _) ((norm_nonneg _).trans d)) (norm_nonneg _)
  simp_rw [←integral_const_mul]
  refine (integral_integral_swap (f:=H) i).trans ?_
  apply integral_congr_ae
  filter_upwards with q
  exact integral_congr_ae (Eventually.of_forall fun z => mul_left_comm _ _ _)

/-- The limiting frequency integral, in the coordinates x = ℓ X of
R13 §2, equals the time test of the backward cumulative history h₀. -/
theorem backward_source_cumulative {ν ℓ B : ℝ} (hν : 0<ν) (hl : 0<ℓ)
    {f : PacketPoint → ℂ} (c : Continuous f) {β ψ : ℝ → ℂ}
    (ib : Integrable β) (ip : IntegrableOn ψ (Ioc 0 (ℓ*B)))
    (fourierWeight : ∀ a : ℝ,0≤a → (∫ η,β η*portPhase η a)=
      ∫ r in Ioc 0 (ℓ*B),ψ r*hitBy (ℓ*a) r) :
    (∫ η,β η*backwardSource ν ℓ η f)=
      ∫ r in Ioc 0 (ℓ*B),ψ r*(∫ q,f (framePoint q)*
        zeroCollisionStep ν ℓ (ℓ*(framePoint q).1) r (framePoint q).2 ∂frameLaw) := by
  have m : Measurable (Function.uncurry (fun η => portPhase (η/ℓ))) := by
    unfold Function.uncurry portPhase
    fun_prop
  have a := swap_source hν ℓ ib c m (fun _ _ => (port_phase_unit _ _).le)
  have d := swap_source hν ℓ ip c (F:=fun r t => hitBy t r)
    (hit_by_measurable.comp measurable_swap) (fun _ _ => hit_by_bound _ _)
  simp only [face_read_phase,Prod.mk.eta] at a
  simp_rw [fun X r w => (step_slots hl ν X r w).2]
  unfold backwardSource
  rw [a,d]
  apply integral_congr_ae
  filter_upwards [frame_interior] with q h
  have e := source_hit_integral hν hl (X:=(framePoint q).1)
    (Ioo_subset_Icc_self h.1) (framePoint q).2 ib ip fourierWeight
  simp only [face_read_phase,Prod.mk.eta] at e
  exact congrArg (_ * ·) e

end
end SlabHeat3D
