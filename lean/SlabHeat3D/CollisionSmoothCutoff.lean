import SlabHeat3D.CollisionOffsetTube
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- Local smooth cutoffs in R6 before (54). The outer cutoff stays fixed
inside the angular patch. Only the cutoff on the three squares shrinks.
Its pullback is continuous across the seam because the outer support
projects into a compact subset of the patch. -/
theorem collision_smooth_cutoff {ν : ℝ} {k : FreeWaves} (C : CollisionMorseChart ν k)
    (R : FreeWaves → WaveOffsets) (z : R k=0) (inv : ∀ w,shiftWaves k (R w)=w)
    (c : ∀ᶠ w in 𝓝 k,ContinuousAt R w)
    {U : Set WaveOffsets} (o : IsOpen U) (u : 0 ∈ U)
    (crit : ∀ x ∈ U,fderiv ℝ (collisionChart ν k) x=0 → (C.fromOffset x).2=0) :
    ∃ V : Set FreeWaves,IsOpen V ∧ k ∈ V ∧ ∀ r : ℝ,0<r →
      ∃ f : WaveOffsets → ℝ,ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ Continuous (f ∘ R) ∧
        (∀ x,f x ∈ Set.Icc (0:ℝ) 1) ∧
        (∀ w ∈ V,fderiv ℝ (collisionChart ν w) 0=0 → f (R w)=1) ∧
        (∀ x,f x≠0 → x ∈ U ∧ ‖(C.fromOffset x).2‖<r) := by
  have t := shiftWaves_continuous k
  have a : shiftWaves k 0=k := by simpa [z] using inv k
  have d : ∀ᶠ x in 𝓝 (0:WaveOffsets),ContinuousAt R (shiftWaves k x) :=
    t.continuousAt.eventually (by rwa [a])
  have e := (C.from_smooth.eventually (by simp)).and d
  obtain ⟨δ,p,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem (o.mem_nhds u) e)
  let g : ContDiffBump (0:WaveOffsets) := ⟨δ/2,δ,by positivity,by linarith⟩
  have l : ∀ᶠ w in 𝓝 k,R w ∈ Metric.ball 0 g.rIn :=
    c.self_of_nhds.preimage_mem_nhds (by rw [z]; exact Metric.ball_mem_nhds _ g.rIn_pos)
  obtain ⟨V,s,v,kV⟩ := mem_nhds_iff.mp l
  refine ⟨V,v,kV,?_⟩
  intro r hr
  let h : ContDiffBump (0:MorseVariable) := ⟨r/2,r,by positivity,by linarith⟩
  let f := fun x => g x*h (C.fromOffset x).2
  have off (x) (hx : x ∉ Metric.closedBall (0:WaveOffsets) δ) : f x=0 := by
    unfold f
    rw [g.zero_of_le_dist (show δ≤dist x 0 from le_of_not_ge hx),zero_mul]
  have sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.closedBall (0:WaveOffsets) δ
    · exact g.contDiff.contDiffAt.mul (h.contDiff.contDiffAt.comp x
        (((b hx).2.1.of_le (by simp)).snd))
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      exact off y hy
  refine ⟨f,sm,continuous_iff_continuousAt.mpr ?_,?_,?_,?_⟩
  · intro w
    by_cases hw : w ∈ shiftWaves k '' Metric.closedBall 0 δ
    · obtain ⟨x,hx,rfl⟩ := hw
      exact sm.continuous.continuousAt.comp (b hx).2.2
    · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [((isCompact_closedBall _ _).image t).isClosed.isOpen_compl.mem_nhds hw]
        with y hy
      exact off _ (fun m => hy ⟨R y,m,inv y⟩)
  · intro x
    exact ⟨mul_nonneg g.nonneg h.nonneg,mul_le_one₀ g.le_one h.nonneg h.le_one⟩
  · intro w hw cw
    have hx := Metric.ball_subset_closedBall (s hw)
    have hy : R w ∈ Metric.closedBall 0 δ :=
      Metric.closedBall_subset_closedBall (le_of_lt g.rIn_lt_rOut) hx
    have cr := crit _ (b hy).1 (by rw [←shifted_collision_derivative,inv]; exact cw)
    unfold f
    rw [g.one_of_mem_closedBall hx,cr,h.one_of_mem_closedBall
      (Metric.mem_closedBall_self h.rIn_pos.le),one_mul]
  · intro x hx
    have m : x ∈ Metric.closedBall 0 δ := by by_contra n; exact hx (off x n)
    refine ⟨(b m).1,?_⟩
    by_contra! n
    exact hx (by unfold f; rw [h.zero_of_le_dist (by simpa using n),mul_zero])

end
end SlabHeat3D
