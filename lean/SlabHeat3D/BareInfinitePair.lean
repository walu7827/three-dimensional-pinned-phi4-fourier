import SlabHeat3D.BareRaySides
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

/-- Infinite lattice sums in (79). Each localFour uses four Haar
coefficients at one common displacement in ℤ³. -/
def bareInfinitePair (ν : ℝ) (f : Fn) (X t : ℝ) (H : Side) :=
  let p := barePositionSide ν 0
  let r := barePositionSide ν t
  let s := bareWorkSide ν f t
  let a := shiftLink p r
  6*localFour a a a (shiftLink H s) X+18*localFour a a (shiftLink H r) (shiftLink p s) X

theorem bare_spatial_four (ν : ℝ) (f : Fn) (X t : ℝ) (H : Side) :
    let p := barePositionSide ν 0
    let r := barePositionSide ν t
    let s := bareWorkSide ν f t
    let a := shiftLink p r
    bareSpatialPair ν f X t H n M=
      6*bareGridFour X a a a (shiftLink H s) n M+
      18*bareGridFour X a a (shiftLink H r) (shiftLink p s) n M := by
  dsimp only
  simp only [bareSpatialPair,bareDisplacement,bare_grid_four_sum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem bare_pair_pass (hν : 0<ν) (hm : Tendsto m atTop atTop)
    {a : ℕ → Fn} {f : Fn} (u : BareRightSlice ν L X a f)
    {H : Side} (c : ∀ i,Continuous (fun z => H z i)) :
    BareTimePass L (fun j n t => bareSpatialPair ν (a j) X t H n (m n))
      (fun j t => bareInfinitePair ν (a j) X t H) (fun t => bareInfinitePair ν f X t H) := by
  have p (i) : Continuous (fun z => barePositionSide ν 0 z i) := bare_position_cont hν false i
  have b := bare_slice_link (r:=fun _ => barePositionSide ν) (s:=barePositionSide ν)
    (H:=barePositionSide ν 0) p u.1
  have d := bare_slice_link (r:=fun j => bareWorkSide ν (a j)) (s:=bareWorkSide ν f) (H:=H) c u.2
  have e := bare_slice_link (r:=fun _ => barePositionSide ν) (s:=barePositionSide ν) (H:=H) c u.1
  have g := bare_slice_link (r:=fun j => bareWorkSide ν (a j)) (s:=bareWorkSide ν f)
    (H:=barePositionSide ν 0) p u.2
  simp_rw [bare_spatial_four]
  exact bare_time_combine (bare_four_pass hm b b b d) (bare_four_pass hm b b e g)

def bareInfiniteWork (ν : ℝ) (h f : Fn) (X t : ℝ) :=
  bareInfinitePair ν f X t (bareInitialSide h)

def bareInfiniteEndpoint (ν : ℝ) (h f : Fn) (X t : ℝ) :=
  bareInfinitePair ν f X t (bareEndSide ν h)

theorem bare_physical_pass (hν : 0<ν) (hm : Tendsto m atTop atTop)
    {a : ℕ → Fn} {f : Fn} (u : BareRightSlice ν L X a f)
    {ι : Type} [Fintype ι] (T : ι → ScalarMode) :
    let h := scalarPolynomial T
    BareTimePass L (fun j n t => bareWorkPair ν h (a j) X t n (m n))
      (fun j => bareInfiniteWork ν h (a j) X) (bareInfiniteWork ν h f X) ∧
    BareTimePass L (fun j n t => bareEndpointPair ν h (a j) X t n (m n))
      (fun j => bareInfiniteEndpoint ν h (a j) X) (bareInfiniteEndpoint ν h f X) := by
  dsimp only
  simp_rw [bare_work_spatial hν,bare_end_spatial hν]
  exact ⟨bare_pair_pass hν hm u (H:=bareInitialSide (scalarPolynomial T)) (bare_initial_cont T),
    bare_pair_pass hν hm u (H:=bareEndSide ν (scalarPolynomial T)) (bare_end_cont hν T)⟩

end
end SlabHeat3D
