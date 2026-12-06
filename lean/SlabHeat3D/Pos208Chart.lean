import SlabHeat3D.Loss208Measure
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
variable {k : FreeWaves}

private def split208 :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) (RealTriple × RealTriple)).symm

private def rotate208 :=
  (ContinuousLinearEquiv.prodAssoc ℝ RealTriple RealTriple RealTriple).symm.trans
    (ContinuousLinearEquiv.prodComm ℝ _ _)

/-- Put the first angle of the third leg in the phase slot. Both
remaining angles of that leg precede the two untouched wave triples. -/
def axes208 : CollisionBox ≃L[ℝ] WaveOffsets :=
  split208.trans (rotate208.trans rotate208)

private theorem axes_law208 : MeasurePreserving axes208 := by
  have m : MeasurePreserving split208 :=
    MeasurePreserving.symm _ (measurePreserving_prodAssoc volume volume volume)
  have r : MeasurePreserving rotate208 :=
    Measure.measurePreserving_swap.comp
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc volume volume volume))
  exact (r.comp r).comp m

include p in
/-- Specialize the R6 implicit graph construction with the specified
internal axis, so the outer wave survives the change of variables. -/
theorem internal_chart208
    (r : fderiv ℝ (collisionChart ν k) 0 (0,0,(1,0,0))≠0) :
    ∃ C : RegularCollisionChart ν k,C.E=axes208 := by
  let E := axes208
  have v : phasePartial (graphPhase ν k E) 0≠0 := by
    unfold phasePartial graphPhase
    rw [fderiv_comp _ ((collision_chart_smooth p k).differentiable (by simp) _)
      E.differentiableAt,E.fderiv,map_zero]
    exact r
  obtain ⟨o,B,b,i,t⟩ := collision_angular_volume k
  have h : E ⁻¹' B ∈ 𝓝 (0:CollisionBox) :=
    E.continuous.continuousAt.preimage_mem_nhds (by simpa using b)
  obtain ⟨e,q,z,s,d⟩ := phase_graph_chart (graphPhase_smooth p k E) v h
  refine ⟨⟨E,axes_law208,e,q,z,d,?_,?_⟩,rfl⟩
  · exact fun _ hx _ hy a => E.injective (i (s hx) (s hy) a)
  · have u := axes_law208.restrict_preimage (E.toHomeomorph.measurableEmbedding.measurableSet_image'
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

theorem outer_chart208 (C : RegularCollisionChart ν k) (e : C.E=axes208)
    (z : CollisionBase) (h : (0,z) ∈ C.e.target) :
    (graphWave k C.E (C.e.symm (0,z))).1=k.1+torusAngles z.2.1 := by
  have a := C.e.right_inv h
  rw [C.eq] at a
  have b := (Prod.mk.inj a).2
  rw [e]
  change k.1+torusAngles (C.e.symm (0,z)).2.2.1=_
  rw [b]

end
end SlabHeat3D.EulerSum
