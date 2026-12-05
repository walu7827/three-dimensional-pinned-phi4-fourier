import SlabHeat3D.WaveSlices
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)

variable {ν : ℝ} (p : 0<ν)

/-- A₃ on dX dk. Conjugating by the Fubini isometry applies exactly
the wave collision operator at each position. -/
def jointCollision : H →L[ℂ] H :=
  waveSliceEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((bareCollisionOperator ν p).compLpL 2 cellLaw).comp
      waveSliceEquiv.toContinuousLinearEquiv.toContinuousLinearMap)

theorem joint_collision_iff {f : PacketPoint → ℂ} (m : MemLp f 2 μ) (z : H) :
    BarePositionAction ν p f z ↔ z=jointCollision p (m.toLp _) := by
  let A := bareCollisionOperator ν p
  have c : waveSlices (jointCollision p (m.toLp _))=A.compLpL 2 cellLaw (waveSlices (m.toLp _)) :=
    waveSliceEquiv.apply_symm_apply _
  have t : ∀ᵐ X ∂cellLaw,⇑(waveSlices (m.toLp _) X) =ᵐ[waveLaw] fun k => f (X,k) := by
    filter_upwards [wave_slices_ae (m.toLp _),Measure.ae_ae_of_ae_prod m.coeFn_toLp] with X h e
    exact h.trans e
  have d : ⇑(waveSlices (jointCollision p (m.toLp _))) =ᵐ[cellLaw]
      fun X => A (waveSlices (m.toLp _) X) := by
    rw [c]
    exact A.coeFn_compLpL _
  constructor
  · intro a
    apply waveSliceEquiv.injective
    change waveSlices z=waveSlices _
    apply Lp.ext
    filter_upwards [a,t,d,wave_slices_ae z] with X h i j k
    obtain ⟨u,h⟩ := h
    have e := Lp.ext (i.trans u.coeFn_toLp.symm)
    rw [j,e]
    exact Lp.ext (k.trans h)
  · rintro rfl
    unfold BarePositionAction
    filter_upwards [t,d,wave_slices_ae (jointCollision p (m.toLp _))] with X i j k
    have u := (Lp.memLp _).ae_eq i
    refine ⟨u,?_⟩
    have e := Lp.ext (i.trans u.coeFn_toLp.symm)
    rw [j,e] at k
    exact k.symm

end
end SlabHeat3D
