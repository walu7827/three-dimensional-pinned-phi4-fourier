import SlabHeat3D.FrameGrid
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

private theorem wave_no_atoms : NoAtoms waveHaar := by
  have t : Tendsto (fun x : ℝ => (x:WaveCircle)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:WaveCircle)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Continuous (fun x : ℝ => (x:WaveCircle)) := AddCircle.continuous_mk' _
      simpa using (h.continuousAt (x:=0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0:ℝ)<2*π by positivity))] with x hx hu
      have p : 0<x := hx
      exact fun e => p.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico
        (show x ∈ Ico (0:ℝ) (2*π) from ⟨p.le,hu⟩)).mp e)
  letI : (𝓝[≠] (0:WaveCircle)).NeBot := t.neBot
  unfold waveHaar
  infer_instance

/-- In the pinned dispersion the normal velocity vanishes at sin k₁=0.
Discard only its Haar null set. No uniform estimate near grazing is used. -/
theorem frame_nongrazing : ∀ᵐ q ∂frameLaw,
    ∃ k : ℝ,(k:WaveCircle)=q.1 ∧ Real.sin k≠0 := by
  letI : NoAtoms waveHaar := wave_no_atoms
  have h : ∀ᵐ w ∂waveHaar,∃ k : ℝ,(k:WaveCircle)=w ∧ Real.sin k≠0 := by
    rw [ae_iff]
    let f := fun j : ℤ => (((j:ℝ)*π:ℝ):WaveCircle)
    apply measure_mono_null _ ((Set.countable_range f).measure_zero waveHaar)
    intro w hw
    obtain ⟨k,_,e⟩ := AddCircle.eq_coe_Ico w
    have a : Real.sin k=0 := by
      by_contra hn
      exact hw ⟨k,e,hn⟩
    obtain ⟨j,rfl⟩ := Real.sin_eq_zero_iff.mp a
    exact ⟨j,e⟩
  exact Measure.quasiMeasurePreserving_fst.ae h

end
end SlabHeat3D
