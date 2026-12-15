import SlabHeat3D.NullChartMeasure
import SlabHeat3D.CollisionSecondDerivative
import SlabHeat3D.CollisionAngularVolume

/-! # M3, pr:gap null space: regular charts with prescribed free legs

Paper (proof of Proposition pr:gap): "On a small patch each projection to
the first and one other leg is a submersion." A regular chart exists for
every measure-preserving linear axis choice whose phase slot has a nonzero
partial; choosing the slot in the third (resp. second) leg leaves the first
two (resp. first and third) legs as free chart coordinates.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Topology

variable {ν : ℝ} {k : FreeWaves}

/-- **A regular chart for any admissible axis choice.** -/
theorem chart_of_axes (p : 0<ν) (E : CollisionBox ≃L[ℝ] WaveOffsets) (hE : MeasurePreserving E)
    (r : fderiv ℝ (collisionChart ν k) 0 (E (1,0))≠0) {N : Set WaveOffsets} (hN : N ∈ 𝓝 0) :
    ∃ C : RegularCollisionChart ν k,C.E=E ∧ C.e.source ⊆ E ⁻¹' N := by
  have v : phasePartial (graphPhase ν k E) 0≠0 := by
    unfold phasePartial graphPhase
    rw [fderiv_comp _ ((collision_chart_smooth p k).differentiable (by simp) _)
      E.differentiableAt,E.fderiv,map_zero]
    exact r
  obtain ⟨o,B,b,i,t⟩ := collision_angular_volume k
  have h : E ⁻¹' (B ∩ N) ∈ 𝓝 (0:CollisionBox) :=
    E.continuous.continuousAt.preimage_mem_nhds (by simpa using inter_mem b hN)
  obtain ⟨e,q,z,s',d⟩ := phase_graph_chart (graphPhase_smooth p k E) v h
  have s : e.source ⊆ E ⁻¹' B := fun x hx => (s' hx).1
  refine ⟨⟨E,hE,e,q,z,d,?_,?_⟩,rfl,fun x hx => (s' hx).2⟩
  · exact fun _ hx _ hy a => E.injective (i (s hx) (s hy) a)
  · have u := hE.restrict_preimage (E.toHomeomorph.measurableEmbedding.measurableSet_image'
      e.open_source.measurableSet)
    change MeasurePreserving E (volume.restrict (E ⁻¹' (E '' e.source)))
      (volume.restrict (E '' e.source)) at u
    rw [E.injective.preimage_image] at u
    have ms : MeasurableSet (shiftWaves k '' (E '' e.source)) :=
      (o _ (E.toHomeomorph.isOpenMap _ e.open_source)).measurableSet
    have a := t.restrict_preimage ms
    rw [Measure.restrict_restrict (t.measurable ms),
      i.preimage_image_inter (Set.image_subset_iff.mpr s)] at a
    unfold graphWave
    rw [Set.image_comp]
    exact a.comp u

/-- The leg velocity covector. -/
def legVel (ν : ℝ) (a : SlabWave) : RealTriple →L[ℝ] ℝ := fderiv ℝ (legChart ν a) 0

/-- **The first variation of the resonance phase.** -/
theorem chart_deriv (p : 0<ν) (k : FreeWaves) (u : WaveOffsets) :
    fderiv ℝ (collisionChart ν k) 0 u=legVel ν k.1 u.1+legVel ν k.2.1 u.2.1-legVel ν k.2.2 u.2.2-
      legVel ν (k.1+k.2.1-k.2.2) (u.1+u.2.1-u.2.2) := by
  have h (x) (A : WaveOffsets →L[ℝ] RealTriple) :=
    (((leg_chart_smooth p x).differentiable (by simp) _).hasFDerivAt.comp 0 A.hasFDerivAt)
  have d := (((h k.1 offsetA).add (h k.2.1 offsetB)).sub (h k.2.2 offsetC)).sub
    (h (k.1+k.2.1-k.2.2) offsetD)
  rw [collision_chart_eq]
  simp only [map_zero] at d
  rw [d.fderiv]
  rfl

/-- Insert the phase slot at component `j` of a wave triple. -/
def ins : Fin 3 → ((ℝ × (ℝ × ℝ)) ≃L[ℝ] RealTriple)
  | 0 => ContinuousLinearEquiv.refl ℝ _
  | 1 => ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm.trans
      ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))).trans
      (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ)
  | 2 => (ContinuousLinearEquiv.prodComm ℝ ℝ (ℝ × ℝ)).trans (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ)

theorem ins_apply (j : Fin 3) (s a b : ℝ) :
    ins j (s,(a,b))=if j=0 then (s,(a,b)) else if j=1 then (a,(s,b)) else (a,(b,s)) := by
  fin_cases j <;> rfl

theorem ins_measure (j : Fin 3) : MeasurePreserving (ins j) := by
  fin_cases j
  · exact MeasurePreserving.id _
  · have a := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ)
    have b := (Measure.measurePreserving_swap (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ))).prod
      (MeasurePreserving.id (volume : Measure ℝ))
    exact (a.comp b).comp (MeasurePreserving.symm _ a)
  · have a := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ)
    exact a.comp (Measure.measurePreserving_swap (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure (ℝ × ℝ))))

/-- Phase slot at component `j` of the third leg; the first two legs free. -/
def slotThird (j : Fin 3) : CollisionBox ≃L[ℝ] WaveOffsets :=
  (((ContinuousLinearEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) (RealTriple × RealTriple)).symm.trans
    ((ins j).prodCongr (ContinuousLinearEquiv.refl ℝ _))).trans
    (ContinuousLinearEquiv.prodComm ℝ _ _)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ RealTriple RealTriple RealTriple)

/-- Phase slot at component `j` of the second leg; the first and third legs free. -/
def slotSecond (j : Fin 3) : CollisionBox ≃L[ℝ] WaveOffsets :=
  ((((ContinuousLinearEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) (RealTriple × RealTriple)).symm.trans
    ((ins j).prodCongr (ContinuousLinearEquiv.refl ℝ _))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ RealTriple RealTriple RealTriple).symm).trans
    ((ContinuousLinearEquiv.prodComm ℝ _ _).prodCongr (ContinuousLinearEquiv.refl ℝ _))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ RealTriple RealTriple RealTriple)

theorem slotThird_apply (j : Fin 3) (s : ℝ) (z : CollisionBase) :
    slotThird j (s,z)=(z.2.1,z.2.2,ins j (s,z.1)) := rfl

theorem slotSecond_apply (j : Fin 3) (s : ℝ) (z : CollisionBase) :
    slotSecond j (s,z)=(z.2.1,ins j (s,z.1),z.2.2) := rfl

theorem slotThird_measure (j : Fin 3) : MeasurePreserving (slotThird j) := by
  have a := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))
    (volume : Measure (RealTriple × RealTriple))
  have b := (ins_measure j).prod (MeasurePreserving.id (volume : Measure (RealTriple × RealTriple)))
  have c := Measure.measurePreserving_swap (μ:=(volume : Measure RealTriple))
    (ν:=(volume : Measure (RealTriple × RealTriple)))
  have d := measurePreserving_prodAssoc (volume : Measure RealTriple) (volume : Measure RealTriple)
    (volume : Measure RealTriple)
  exact ((d.comp c).comp b).comp (MeasurePreserving.symm _ a)

theorem slotSecond_measure (j : Fin 3) : MeasurePreserving (slotSecond j) := by
  have a := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))
    (volume : Measure (RealTriple × RealTriple))
  have b := (ins_measure j).prod (MeasurePreserving.id (volume : Measure (RealTriple × RealTriple)))
  have d := measurePreserving_prodAssoc (volume : Measure RealTriple) (volume : Measure RealTriple)
    (volume : Measure RealTriple)
  have c := (Measure.measurePreserving_swap (μ:=(volume : Measure RealTriple))
    (ν:=(volume : Measure RealTriple))).prod (MeasurePreserving.id (volume : Measure RealTriple))
  exact (((d.comp c).comp (MeasurePreserving.symm _ d)).comp b).comp (MeasurePreserving.symm _ a)

theorem covector_ne_zero {w : RealTriple →L[ℝ] ℝ} (h : w ≠ 0) : ∃ j : Fin 3,w (ins j (1,(0,0)))≠0 := by
  by_contra hc
  push_neg at hc
  apply h
  refine ContinuousLinearMap.ext fun x => ?_
  have e : x=x.1 • ins 0 (1,(0,0))+x.2.1 • ins 1 (1,(0,0))+x.2.2 • ins 2 (1,(0,0)) := by
    simp only [ins_apply]; ext <;> simp
  rw [e,map_add,map_add,map_smul,map_smul,map_smul,hc 0,hc 1,hc 2]
  simp

/-- **A chart with the slot in the third leg** when `V(k₃)≠V(k₂)`. -/
theorem chart_third (p : 0<ν) (h : legVel ν (k.1+k.2.1-k.2.2) ≠ legVel ν k.2.2)
    {N : Set WaveOffsets} (hN : N ∈ 𝓝 0) :
    ∃ j,∃ C : RegularCollisionChart ν k,C.E=slotThird j ∧ C.e.source ⊆ slotThird j ⁻¹' N := by
  obtain ⟨j,hj⟩ := covector_ne_zero (sub_ne_zero.2 h)
  refine ⟨j,chart_of_axes p _ (slotThird_measure j) ?_ hN⟩
  rw [chart_deriv p,slotThird_apply]
  rw [ContinuousLinearMap.sub_apply] at hj
  simp only [Prod.fst_zero,Prod.snd_zero,Prod.mk_zero_zero,map_zero,add_zero,zero_add,zero_sub,map_neg,
    sub_neg_eq_add] at hj ⊢
  convert hj using 1; ring

/-- **A chart with the slot in the second leg** when `V(k₁)≠V(k₃)`. -/
theorem chart_second (p : 0<ν) (h : legVel ν k.2.1 ≠ legVel ν (k.1+k.2.1-k.2.2))
    {N : Set WaveOffsets} (hN : N ∈ 𝓝 0) :
    ∃ j,∃ C : RegularCollisionChart ν k,C.E=slotSecond j ∧ C.e.source ⊆ slotSecond j ⁻¹' N := by
  obtain ⟨j,hj⟩ := covector_ne_zero (sub_ne_zero.2 h)
  refine ⟨j,chart_of_axes p _ (slotSecond_measure j) ?_ hN⟩
  rw [chart_deriv p,slotSecond_apply]
  rw [ContinuousLinearMap.sub_apply] at hj
  simp only [Prod.fst_zero,Prod.snd_zero,Prod.mk_zero_zero,map_zero,add_zero,zero_add,sub_zero] at hj ⊢
  exact hj

theorem chart_symm_snd (C : RegularCollisionChart ν k) {z : CollisionBase} (h : (0,z) ∈ C.e.target) :
    (C.e.symm (0,z)).2=z := by
  have a := C.e.right_inv h
  rw [C.eq] at a
  exact (Prod.mk.inj a).2

/-- The slot value over a chart point. -/
def slotValue (C : RegularCollisionChart ν k) (z : CollisionBase) : ℝ := (C.e.symm (0,z)).1

theorem chartPoint_third {C : RegularCollisionChart ν k} {j : Fin 3} (e : C.E=slotThird j)
    {z : CollisionBase} (h : (0,z) ∈ C.e.target) :
    chartPoint C z=(k.1+torusAngles z.2.1,k.2.1+torusAngles z.2.2,
      k.2.2+torusAngles (ins j (slotValue C z,z.1))) := by
  classical
  unfold chartPoint
  rw [if_pos h]
  unfold graphWave
  rw [Function.comp_apply,e]
  have q : C.e.symm (0,z)=(slotValue C z,z) := Prod.ext rfl (chart_symm_snd C h)
  rw [q,slotThird_apply]; rfl

theorem chartPoint_second {C : RegularCollisionChart ν k} {j : Fin 3} (e : C.E=slotSecond j)
    {z : CollisionBase} (h : (0,z) ∈ C.e.target) :
    chartPoint C z=(k.1+torusAngles z.2.1,k.2.1+torusAngles (ins j (slotValue C z,z.1)),
      k.2.2+torusAngles z.2.2) := by
  classical
  unfold chartPoint
  rw [if_pos h]
  unfold graphWave
  rw [Function.comp_apply,e]
  have q : C.e.symm (0,z)=(slotValue C z,z) := Prod.ext rfl (chart_symm_snd C h)
  rw [q,slotSecond_apply]; rfl

end
end SlabHeat3D
