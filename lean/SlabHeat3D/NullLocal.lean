import SlabHeat3D.NullAxes

/-! # M3, pr:gap null space: local integrability of lifted wave functions

The leg offsets in a regular chart range over the half-open box
`(-π,π]³`, on which `t ↦ c+t` carries Lebesgue measure to `(2π)³` times
the wave law. Hence an `L¹` wave function is integrable in each leg offset.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Topology Real ENNReal

open private wave_fundamental Fundamental from SlabHeat3D.CollisionAngularVolume

/-- The lifted box of one leg. -/
theorem wave_box (c : SlabWave) : ∃ B ∈ 𝓝 (0:RealTriple),Set.InjOn (fun t => c+torusAngles t) B ∧
    MeasurePreserving (fun t => c+torusAngles t) (volume.restrict B)
      ((ENNReal.ofReal (2*π))^3 • waveLaw) := (wave_fundamental c).2

theorem torusAngles_add (a b : RealTriple) : torusAngles (a+b)=torusAngles a+torusAngles b := by
  simp [torusAngles]

theorem sub_triple_law (y₀ : RealTriple) :
    MeasurePreserving (fun y : RealTriple => y-y₀) volume volume := by
  have a := measurePreserving_sub_right (volume : Measure ℝ) y₀.1
  have b := measurePreserving_sub_right (volume : Measure ℝ) y₀.2.1
  have c := measurePreserving_sub_right (volume : Measure ℝ) y₀.2.2
  exact a.prod (b.prod c)

/-- **An integrable wave function is locally integrable in each angular chart.** -/
theorem lift_locInt {F : SlabWave → ℝ} (hF : Integrable F waveLaw) (c : SlabWave) :
    LocallyIntegrable (fun y : RealTriple => F (c+torusAngles y)) volume := by
  intro y₀
  obtain ⟨B,hB,-,m⟩ := wave_box (c+torusAngles y₀)
  have hs : (fun y => y-y₀) ⁻¹' interior B ∈ 𝓝 y₀ :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using hB)
  refine ⟨_,hs,?_⟩
  have T := (sub_triple_law y₀).restrict_preimage (s:=interior B) isOpen_interior.measurableSet
  have i : Integrable (fun t => F (c+torusAngles y₀+torusAngles t)) (volume.restrict B) :=
    (m.integrable_comp (hF.aestronglyMeasurable.smul_measure _)).2
      (hF.smul_measure (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  have i' := i.mono_measure (Measure.restrict_mono interior_subset le_rfl)
  have j := (T.integrable_comp i'.aestronglyMeasurable).2 i'
  refine j.congr (Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply]
  rw [add_assoc,←torusAngles_add,add_sub_cancel]

end
end SlabHeat3D
