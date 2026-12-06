import SlabHeat3D.BareFourPass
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

theorem bare_position_ray (hν : 0<ν) (L : ℝ) :
    RayMatrixLimit L (fun _ => barePositionSymbol ν) (barePositionSymbol ν) := by
  have d : RayMatrixLimit L (fun _ _ x => bareSymbol ν x) (fun _ x => bareSymbol ν x) :=
    fun i j => ray_short_fixed L ((bare_chart_approx ν L) i j).exactCont
  have c : RayMatrixLimit L (fun _ t x => lineSymbol ν t x) (fun t x => lineSymbol ν t x) :=
    fun i j => ray_short_fixed L (bare_line_joint hν i j)
  exact ray_short_matrix_mul c d

theorem bare_work_ray (hν : 0<ν) {a : ℕ → Fn} {f : Fn}
    (h : RayMatrixLimit L (fun j _ => branchMatrix (a j)) (fun _ => branchMatrix f)) :
    RayLineLimit L (fun j => bareWorkSide ν (a j)) (bareWorkSide ν f) := by
  have d : RayMatrixLimit L (fun _ _ x => bareSymbol ν x) (fun _ x => bareSymbol ν x) :=
    fun i j => ray_short_fixed L ((bare_chart_approx ν L) i j).exactCont
  have v : RayMatrixLimit L (fun j _ x => -(show Matrix Bool Bool ℂ from branchMatrix (a j) x))
      (fun _ x => -(show Matrix Bool Bool ℂ from branchMatrix f x)) := by
    intro i j
    simpa only [neg_one_mul,Matrix.neg_apply] using
      ray_short_mul (ray_short_fixed L (f:=fun _ _ => (-1:ℂ)) continuous_const) (h i j)
  exact ray_short_matrix_mul v (ray_short_matrix_mul d (bare_position_ray hν L)) true

theorem bare_position_cont (hν : 0<ν) (i j : Bool) :
    Continuous (fun z => barePositionSymbol ν 0 z i j) :=
  by
    simp only [barePositionSymbol,Matrix.mul_apply]
    exact continuous_finset_sum _ fun b _ => (line_symbol_cont hν 0 i b).mul (bare_symbol_cont ν b j)

theorem bare_initial_cont {ι : Type} [Fintype ι] (T : ι → ScalarMode) (j : Bool) :
    Continuous (fun z => bareInitialSide (scalarPolynomial T) z j) :=
  (bare_branch_cont T true j).neg

theorem bare_end_cont (hν : 0<ν) {ι : Type} [Fintype ι] (T : ι → ScalarMode) (j : Bool) :
    Continuous (fun z => bareEndSide ν (scalarPolynomial T) z j) :=
  by
    simp only [bareEndSide,Matrix.mul_apply]
    exact continuous_finset_sum _ fun b _ => (bare_position_cont hν false b).mul (bare_branch_cont T b j)

/-- Choose the exceptional set using only the transported rows, before
the test and before choosing between the two left sides of (78). -/
def BareRightSlice (ν L X : ℝ) (a : ℕ → Fn) (f : Fn) : Prop :=
  (∀ i,BareSliceLine X L (fun _ t z => barePositionSide ν t (reverseWave z) i)
    (fun t z => barePositionSide ν t (reverseWave z) i)) ∧
  ∀ i,BareSliceLine X L (fun j t z => bareWorkSide ν (a j) t (reverseWave z) i)
    (fun t z => bareWorkSide ν f t (reverseWave z) i)

theorem bare_right_slice (hν : 0<ν) {a : ℕ → Fn} {f : Fn}
    (h : RayMatrixLimit L (fun j _ => branchMatrix (a j)) (fun _ => branchMatrix f)) :
    ∀ᵐ X ∂cellLaw,BareRightSlice ν L X a f :=
  (ae_all_iff.mpr fun i => bare_slice_line (ray_short_reverse (bare_position_ray hν L false i))).and
    (ae_all_iff.mpr fun i => bare_slice_line (ray_short_reverse (bare_work_ray hν h i)))

end
end SlabHeat3D
