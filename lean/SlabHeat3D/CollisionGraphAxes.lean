import SlabHeat3D.CollisionPoissonSlice
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- Move a nonzero component of a linear functional to the first
slot by cycling three equal factors. Both uses are permutations of
the original real angles. -/
private theorem select_triple {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    (L : (X × X × X) →L[ℝ] ℝ) (h : ∃ u,L u≠0) :
    ∃ E : (X × X × X) ≃L[ℝ] (X × X × X),MeasurePreserving E ∧ ∃ x,L (E (x,0,0))≠0 := by
  let R := (ContinuousLinearEquiv.prodAssoc ℝ X X X).symm.trans
    (ContinuousLinearEquiv.prodComm ℝ _ _)
  have m : MeasurePreserving R :=
    Measure.measurePreserving_swap.comp
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc volume volume volume))
  obtain ⟨⟨a,b,c⟩,n⟩ := h
  by_cases p : L (a,0,0)=0
  · by_cases q : L (0,b,0)=0
    · refine ⟨R.trans R,m.comp m,c,show L (0,0,c)≠0 from ?_⟩
      intro r
      apply n
      rw [show (a,b,c)=(a,0,0)+(0,b,0)+(0,0,c) by simp [Prod.mk_add_mk],
        map_add,map_add,p,q,r,add_zero,add_zero]
    · exact ⟨R,m,b,q⟩
  · exact ⟨ContinuousLinearEquiv.refl ℝ _,MeasurePreserving.id volume,a,p⟩

/-- R6 before (54). Select one of the nine angular partial derivatives
without introducing a scale factor in the eight remaining angles. -/
theorem collision_graph_axes (L : WaveOffsets →L[ℝ] ℝ) (n : L≠0) :
    ∃ E : CollisionBox ≃L[ℝ] WaveOffsets,MeasurePreserving E ∧ L (E (1,0))≠0 := by
  have h : ∃ u,L u≠0 := by
    by_contra! z
    exact n (ContinuousLinearMap.ext z)
  obtain ⟨A,m,a,b⟩ := select_triple L h
  let j := ContinuousLinearMap.inl ℝ RealTriple (RealTriple × RealTriple)
  let D := L.comp (A.toContinuousLinearMap.comp j)
  obtain ⟨B,v,t,s⟩ := select_triple D ⟨a,b⟩
  let E := (ContinuousLinearEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) (RealTriple × RealTriple)).symm
  have e : MeasurePreserving E :=
    MeasurePreserving.symm _ (measurePreserving_prodAssoc volume volume volume)
  refine ⟨(E.trans (B.prodCongr (ContinuousLinearEquiv.refl ℝ _))).trans A,
    m.comp ((v.prod (MeasurePreserving.id volume)).comp e),?_⟩
  change D (B (1,0,0))≠0
  intro z
  apply s
  rw [show (t,(0:ℝ),(0:ℝ))=t • ((1,0,0) : RealTriple) by simp,
    map_smul,map_smul,z,smul_zero]

end
end SlabHeat3D
