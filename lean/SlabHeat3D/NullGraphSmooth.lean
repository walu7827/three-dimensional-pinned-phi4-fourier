import SlabHeat3D.NullBump
import SlabHeat3D.CollisionGraphTest
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! # M3, pr:gap null space: the graph test of a smooth cutoff is smooth

The graph density of a cutoff that is smooth in angular charts and
supported in a compact subset of the patch is a `C¹` function with compact
support inside the chart target.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Topology Real ContDiff

variable {ν : ℝ} {k : FreeWaves}

/-- The support of a graph test lies in a compact subset of the target. -/
theorem graphTest_support (C : RegularCollisionChart ν k) {f : FreeWaves → ℝ}
    {K : Set FreeWaves} (b : IsCompact K) (s : K ⊆ collisionPatch C)
    (u : Function.support f ⊆ K) :
    ∃ L,IsCompact L ∧ L ⊆ C.e.target ∧ Function.support (collisionGraphTest C f) ⊆ L := by
  let T := graphWave k C.E
  let R := Function.invFunOn T C.e.source
  have i : Set.LeftInvOn R T C.e.source := C.inj.leftInvOn_invFunOn
  have r : ContinuousOn R (collisionPatch C) :=
    ((graphWave_open k C.E).restrict C.e.open_source).continuousOn_image_of_leftInvOn i
  have maps : Set.MapsTo R K C.e.source := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := s hw
    rwa [show R (graphWave k C.E x)=x from i hx]
  refine ⟨(C.e ∘ R) '' K,b.image_of_continuousOn (C.e.continuousOn.comp (r.mono s) maps),?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact C.e.map_source (maps hw)
  · intro y hy
    change collisionGraphTest C f y≠0 at hy
    have ty : y ∈ C.e.target := by
      by_contra n
      exact hy (Set.indicator_of_notMem n _)
    rw [collisionGraphTest,Set.indicator_of_mem ty] at hy
    have a : f (T (C.e.symm y))≠0 := fun z => hy (by rw [show
      f (graphWave k C.E (C.e.symm y))=0 from z,zero_div])
    exact ⟨T (C.e.symm y),u a,by rw [Function.comp_apply,i (C.e.map_target ty),C.e.right_inv ty]⟩

theorem phasePartial_smooth (p : 0<ν) (k : FreeWaves) (E : CollisionBox ≃L[ℝ] WaveOffsets) :
    ContDiff ℝ 1 (phasePartial (graphPhase ν k E)) := by
  unfold phasePartial
  exact ((graphPhase_smooth p k E).fderiv_right (m:=1) (by simp)).clm_apply contDiff_const

/-- **The graph test of a chart-smooth cutoff is `C¹`.** -/
theorem graphTest_smooth (p : 0<ν) (C : RegularCollisionChart ν k) {f : FreeWaves → ℝ}
    (hf : ContDiff ℝ 1 (fun u => f (shiftWaves k u)))
    {K : Set FreeWaves} (b : IsCompact K) (s : K ⊆ collisionPatch C)
    (u : Function.support f ⊆ K) : ContDiff ℝ 1 (collisionGraphTest C f) := by
  obtain ⟨L,hL,hLt,hsL⟩ := graphTest_support C b s u
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases ty : y ∈ C.e.target
  · have a : ContDiffAt ℝ 1 C.e.symm y := (chart_symm_smooth p C ty).of_le (by simp)
    have n := C.regular _ (C.e.map_target ty)
    have g : ContDiffAt ℝ 1 (fun x => f (graphWave k C.E (C.e.symm x))) y :=
      (hf.comp C.E.contDiff).contDiffAt.comp y a
    have d : ContDiffAt ℝ 1 (fun x => |phasePartial (graphPhase ν k C.E) (C.e.symm x)|) y :=
      ContDiffAt.comp (g:=fun t : ℝ => |t|) y (contDiffAt_abs n)
        ((phasePartial_smooth p k C.E).contDiffAt.comp y a)
    apply (g.div d (abs_ne_zero.mpr n)).congr_of_eventuallyEq
    filter_upwards [C.e.open_target.mem_nhds ty] with x hx
    exact Set.indicator_of_mem hx _
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds (show y ∈ Lᶜ from fun h => ty (hLt h))]
      with x hx
    exact not_ne_iff.mp (fun h => hx (hsL h))

end
end SlabHeat3D
