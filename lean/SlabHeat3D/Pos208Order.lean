import SlabHeat3D.Pos208Graph
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate

/-- A lower bound tested on continuous cutoffs holds at every point
of the open set, since every nonempty open set has positive Haar mass. -/
theorem tested_lower208 {U : Set SlabWave} (o : IsOpen U) {H : SlabWave → ℝ≥0∞}
    (c : Continuous H) {L : ℝ≥0∞}
    (h : ∀ g : SlabWave → ℝ,Continuous g → (∀ x,g x∈Set.Icc 0 1) → Function.support g ⊆ U →
      L*(∫⁻ x,ENNReal.ofReal (g x) ∂waveLaw)≤∫⁻ x,H x*ENNReal.ofReal (g x) ∂waveLaw)
    (x : SlabWave) (hx : x∈U) : L≤H x := by
  by_contra! v
  obtain ⟨r,b,d⟩ := exists_between v
  let V := U ∩ {y | H y<r}
  have j : IsOpen V := o.inter (isOpen_lt c continuous_const)
  obtain ⟨g,a,z,_,e⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x:=x))
    j.isClosed_compl (Set.disjoint_left.mpr (by rintro _ rfl; exact fun n => n ⟨hx,b⟩))
  have s : Function.support g ⊆ V := fun y t => by
    by_contra n
    exact t (z n)
  let G := fun y => ENNReal.ofReal (g y)
  have cg : Continuous G := ENNReal.continuous_ofReal.comp g.continuous
  let M := ∫⁻ y,G y ∂waveLaw
  haveI : Measure.IsOpenPosMeasure waveLaw := by unfold waveLaw waveHaar; infer_instance
  have nz : M≠0 := by
    intro w
    have u := Measure.eq_of_ae_eq ((lintegral_eq_zero_iff cg.measurable).mp w) cg continuous_zero
    have t : g x=1 := a (Set.mem_singleton x)
    simpa [G,t] using congrFun u x
  have mt : M≠⊤ := by
    have m : M≤∫⁻ _ : SlabWave,(1:ℝ≥0∞) ∂waveLaw :=
      lintegral_mono fun y => by simpa [G] using ENNReal.ofReal_le_ofReal (e y).2
    exact (lt_of_le_of_lt m (by simp)).ne
  apply d.not_ge
  apply (ENNReal.mul_le_mul_iff_right nz mt).mp
  rw [mul_comm M,mul_comm M r]
  refine (h g g.continuous e (s.trans inter_subset_left)).trans ?_
  unfold M
  rw [← lintegral_const_mul r cg.measurable]
  apply lintegral_mono
  intro y
  by_cases t : g y=0
  · simp [G,t]
  · exact mul_le_mul_of_nonneg_right (s t).2.le (zero_le _)

end
end SlabHeat3D.EulerSum
