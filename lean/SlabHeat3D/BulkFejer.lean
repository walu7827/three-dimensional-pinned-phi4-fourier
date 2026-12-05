import SlabHeat3D.BulkRegularity
import SlabHeat3D.FejerPolynomial
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

/-- Choose zero off the full-measure open set only for the bounded
representative used in the Fejér integrals. -/
def bulkEntry (ν B η : ℝ) (f : PacketPoint → ℂ) (i j : Bool) : PacketPoint → ℂ :=
  bulkRegular.indicator (fun x => branchMatrix (reflectedBulkSymbol ν B η f) x i j)

def bulkFejer (ν B η : ℝ) (f : PacketPoint → ℂ) := fejerPolynomial (bulkEntry ν B η f)

variable {ν B : ℝ} (hν : 0<ν) (η : ℝ) {f : PacketPoint → ℂ}
include hν

private theorem entry_cont (B : ℝ) (c : Continuous f) (i j : Bool) {x} (hx : x ∈ bulkRegular) :
    ContinuousAt (bulkEntry ν B η f i j) x := by
  have a : ContinuousAt (fun y => branchMatrix (reflectedBulkSymbol ν B η f) y i j) x := by
    simp only [branchMatrix,polarSymbol,Fintype.sum_bool]
    exact (((bulk_branch_cont hν η B c hx true).mul continuousAt_const).mul continuousAt_const).add
      (((bulk_branch_cont hν η B c hx false).mul continuousAt_const).mul continuousAt_const)
  apply a.congr_of_eventuallyEq
  filter_upwards [bulk_regular_open.mem_nhds hx] with y hy
  exact indicator_of_mem hy _

private theorem entry_meas (B : ℝ) (c : Continuous f) (i j : Bool) :
    AEStronglyMeasurable (fun t => bulkEntry ν B η f i j (framePoint t)) frameLaw := by
  have a : ContinuousOn (bulkEntry ν B η f i j) bulkRegular :=
    fun _ h => (entry_cont hν η B c i j h).continuousWithinAt
  have p : Continuous framePoint := by unfold framePoint; fun_prop
  have v := (a.comp p.continuousOn (mapsTo_preimage framePoint bulkRegular)).aestronglyMeasurable
    (μ:=frameLaw) (bulk_regular_open.preimage p).measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem (s:=framePoint ⁻¹' bulkRegular) bulk_regular_ae] at v
  exact v

variable (hb : 0≤B) {C : ℝ} (cp : 0≤C)
    (b : ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ‖f x‖≤C)
include hb cp b

theorem bulk_entry_bound (i j : Bool) (x : PacketPoint) :
    ‖bulkEntry ν B η f i j x‖≤2*(B*C) := by
  by_cases hx : x ∈ bulkRegular
  · rw [bulkEntry,indicator_of_mem hx,branchMatrix,polarSymbol]
    have p (s u : Bool) : ‖energyPolar s u‖≤1 := by
      have h : 1≤Real.sqrt 2 := by norm_num
      unfold energyPolar
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
        div_le_one (by positivity)]
      cases u <;> cases s <;> simp [h]
    apply (norm_sum_le _ _).trans
    rw [two_mul,←show (∑ _ : Bool,B*C)=B*C+B*C by rw [Fintype.sum_bool]]
    apply sum_le_sum
    intro s _
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_right (by positivity) (p s j)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (p s i)).trans (bulk_branch_bound hν η hb hx s b))
  · rw [bulkEntry,indicator_of_notMem hx,norm_zero]
    positivity

/-- The output polynomials have one sup bound for all orders. On almost
every frame they recover the original matrix including both off-diagonals. -/
theorem bulk_fejer_comparison (c : Continuous f) :
    (∀ n x i j,‖slabSymbol (bulkFejer ν B η f n) x i j‖≤2*(B*C)) ∧
      ∀ᵐ q ∂frameLaw,∀ i j,Tendsto (fun n => slabSymbol (bulkFejer ν B η f n) (framePoint q) i j)
        atTop (𝓝 (branchMatrix (reflectedBulkSymbol ν B η f) (framePoint q) i j)) := by
  have e (n x i j) := fejer_polynomial_value (bulkEntry ν B η f) n x i j
    (bulk_entry_bound hν η hb cp b i j) (entry_meas hν η B c i j)
  constructor
  · intro n x i j
    rw [bulkFejer,e]
    exact frame_mean_bound (bulk_entry_bound hν η hb cp b i j) _ _
  · filter_upwards [bulk_regular_ae] with q h
    intro i j
    simp_rw [bulkFejer,e]
    have u := frame_mean_limit (by positivity) (bulk_entry_bound hν η hb cp b i j)
      (entry_meas hν η B c i j) h.1 (entry_cont hν η B c i j h)
    rwa [show bulkEntry ν B η f i j (framePoint q)=_ from indicator_of_mem h
      (fun x => branchMatrix (reflectedBulkSymbol ν B η f) x i j)] at u

end
end SlabHeat3D
