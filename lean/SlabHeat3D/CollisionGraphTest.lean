import SlabHeat3D.RegularCollisionChart
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


def collisionPatch {ν : ℝ} {k : FreeWaves} (C : RegularCollisionChart ν k) :=
  graphWave k C.E '' C.e.source

theorem collision_patch_open {ν : ℝ} {k : FreeWaves} (C : RegularCollisionChart ν k) :
    IsOpen (collisionPatch C) := graphWave_open k C.E _ C.e.open_source

theorem collision_patch_center {ν : ℝ} {k : FreeWaves} (C : RegularCollisionChart ν k) :
    k ∈ collisionPatch C :=
  ⟨0,C.center,by simp [graphWave,shiftWaves,torusAngles,show ((0,0,0):SlabWave)=0 from rfl]⟩

/-- A test in phase coordinates, extended by zero off the chart. Its
restriction to (0,z) is the regular graph density times the original test. -/
def collisionGraphTest {ν : ℝ} {k : FreeWaves} (C : RegularCollisionChart ν k)
    (f : FreeWaves → ℝ) : CollisionBox → ℝ :=
  C.e.target.indicator fun y =>
    f (graphWave k C.E (C.e.symm y)) / |phasePartial (graphPhase ν k C.E) (C.e.symm y)|

theorem collision_graph_test_continuous {ν : ℝ} (p : 0<ν) {k : FreeWaves}
    (C : RegularCollisionChart ν k) (f : FreeWaves → ℝ) (c : Continuous f)
    {K : Set FreeWaves} (b : IsCompact K) (s : K ⊆ collisionPatch C)
    (u : Function.support f ⊆ K) :
    Continuous (collisionGraphTest C f) ∧ HasCompactSupport (collisionGraphTest C f) := by
  let T := graphWave k C.E
  let R := Function.invFunOn T C.e.source
  have i : Set.LeftInvOn R T C.e.source := C.inj.leftInvOn_invFunOn
  have r : ContinuousOn R (collisionPatch C) :=
    ((graphWave_open k C.E).restrict C.e.open_source).continuousOn_image_of_leftInvOn i
  have maps : Set.MapsTo R K C.e.source := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := s hw
    rwa [show R (graphWave k C.E x)=x from i hx]
  let L := (C.e ∘ R) '' K
  have l : IsCompact L := b.image_of_continuousOn
    (C.e.continuousOn.comp (r.mono s) maps)
  have sub : L ⊆ C.e.target := by
    rintro _ ⟨w,hw,rfl⟩
    exact C.e.map_source (maps hw)
  have supp : Function.support (collisionGraphTest C f) ⊆ L := by
    intro y hy
    change collisionGraphTest C f y≠0 at hy
    have ty : y ∈ C.e.target := by
      by_contra n
      exact hy (Set.indicator_of_notMem n _)
    rw [collisionGraphTest,Set.indicator_of_mem ty] at hy
    have a : f (T (C.e.symm y))≠0 := fun z => hy (by rw [show
      f (graphWave k C.E (C.e.symm y))=0 from z,zero_div])
    exact ⟨T (C.e.symm y),u a,by rw [Function.comp_apply,i (C.e.map_target ty),C.e.right_inv ty]⟩
  refine ⟨continuous_iff_continuousAt.mpr ?_,HasCompactSupport.of_support_subset_isCompact l supp⟩
  intro y
  by_cases ty : y ∈ C.e.target
  · have a := C.e.continuousAt_symm ty
    have d := phasePartial_continuous (graphPhase_smooth p k C.E)
    have q := ((c.comp (graphWave_continuous k C.E)).continuousAt.comp a).div
      (d.abs.continuousAt.comp a) (abs_ne_zero.mpr (C.regular _ (C.e.map_target ty)))
    apply q.congr_of_eventuallyEq
    filter_upwards [C.e.open_target.mem_nhds ty] with x hx
    exact Set.indicator_of_mem hx _
  · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [l.isClosed.isOpen_compl.mem_nhds (show y ∈ Lᶜ from fun h => ty (sub h))]
      with x hx
    exact not_ne_iff.mp (fun h => hx (supp h))

end
end SlabHeat3D
