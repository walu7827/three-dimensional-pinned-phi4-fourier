import SlabHeat3D.Pos208Chart
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ}
variable {k : FreeWaves}

/-- Smooth bump in the centered angular coordinates of R6, extended
by zero inside the regular patch. The graph formula needs continuity. -/
theorem cutoff208 (C : RegularCollisionChart ν k) :
    ∃ (K : Set FreeWaves) (f : FreeWaves → ℝ),IsCompact K ∧ K ⊆ collisionPatch C ∧
      Continuous f ∧ Function.support f ⊆ K ∧ (∀ w,f w ∈ Set.Icc (0:ℝ) 1) ∧ f k=1 := by
  obtain ⟨R,_,z,v,c,_⟩ := collision_angle_section k
  have t := shiftWaves_continuous k
  have e : shiftWaves k 0=k := by simpa [z] using v k
  have a := (collision_patch_open C).mem_nhds (collision_patch_center C)
  have b : Tendsto (shiftWaves k) (𝓝 0) (𝓝 (shiftWaves k 0)) := t.continuousAt
  rw [e] at b
  obtain ⟨r,h,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (b (inter_mem a c))
  let g : ContDiffBump (0:WaveOffsets) := ⟨r/2,r,by positivity,by linarith⟩
  let K := shiftWaves k '' Metric.closedBall 0 r
  have i : IsCompact K := (isCompact_closedBall _ _).image t
  have off (w) (hw : w ∉ K) : g (R w)=0 :=
    g.zero_of_le_dist (show r≤dist (R w) 0 from
      le_of_not_ge (fun q => hw ⟨R w,q,v w⟩))
  refine ⟨K,g ∘ R,i,Set.image_subset_iff.mpr (fun _ hx => (s hx).1),?_,?_,
    fun _ => ⟨g.nonneg,g.le_one⟩,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro w
    by_cases hw : w ∈ K
    · obtain ⟨x,hx,rfl⟩ := hw
      have sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := g.contDiff
      exact sm.continuous.continuousAt.comp (s hx).2
    · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [i.isClosed.isOpen_compl.mem_nhds hw] with y hy
      exact off y hy
  · exact fun w hw => Classical.byContradiction fun q => hw (off w q)
  · rw [Function.comp_apply,z,g.one_of_mem_closedBall (Metric.mem_closedBall_self g.rIn_pos.le)]

end
end SlabHeat3D.EulerSum
