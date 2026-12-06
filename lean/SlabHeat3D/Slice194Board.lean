import SlabHeat3D.Slice194Near
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {k l : ℕ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "C" => forwardCost ν 1
local notation "X" => ComplexSlots (SlabCoord (Site n M)) (l+1)
open Fin.CommRing

/-- R22 (194), third bullet. The cut is uniform over the retained
coordinate. The Euclidean norm is taken before the partition sum. -/
theorem slice_board194 (k : ℕ) (second : Bool) (r : ℕ) (K : X) {b : ℝ} (bp : 0≤b)
    (read : Reads194 U K (l-2+1) b) :
    stack194 (fun i => layerSize (multi194 p a s k second (headSlices K i)))≤
      power194 second ε*(cost194 ν k l*
        (Real.sqrt (count194 r)*(C^(l-2)*b)+Real.exp (-rate194 ν (k+l)*r)*(C^l*layerSize K))) := by
  classical
  have cp := zero_le_one.trans (forward_cost_one (ν:=ν) (show (0:ℝ)≤1 from zero_le_one))
  let Z₀ := fun i => chartAction194 U (headSlices K i)
  let A := fun (q : Finpartition (univ : Finset (Fin k ⊕ Fin l))) i =>
    act194 (matrix194 p a s q second) (Z₀ i)
  let N := Real.sqrt (count194 r)*(C^(l-2)*b)
  let E := Real.exp (-rate194 ν (k+l)*r)
  have sz : stack194 (fun i => layerSize (Z₀ i))≤C^l*layerSize K := by
    refine (stack_mono194 (fun i => layer_size_nonneg _) (fun i =>
      chart_size194 p a s (headSlices K i))).trans_eq ?_
    rw [stack_mul194 (pow_nonneg cp _),stack_head194]
  have each (q) (hq : q ∈ others194 k l) :
      stack194 (fun i => layerSize (A q i))≤
        tailBudget194 ν q*(power194 second ε*(N+E*(C^l*layerSize K))) := by
    unfold others194 at hq
    obtain ⟨B,hb,e,marks⟩ := layout194 (mem_filter.mp hq).2
    let w := power194 second ε*tailBudget194 ν q
    have wp : 0≤w := mul_nonneg (power_pos194 a second) (budget_pos194 p q)
    have ep : 0≤E := (Real.exp_pos _).le
    have cut (i) : layerSize (A q i)≤w*layerSize (near194 e r (Z₀ i))+w*E*layerSize (Z₀ i) := by
      have t := cut194 p a s (mem_filter.mp hq).1 hb second e marks r (Z₀ i)
      dsimp only at t
      rw [card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at t
      exact t
    refine (stack_mono194 (fun i => layer_size_nonneg _) cut).trans
      ((stack_add194 (fun i => w*layerSize (near194 e r (Z₀ i)))
        (fun i => w*E*layerSize (Z₀ i))).trans ?_)
    rw [stack_mul194 wp,stack_mul194 (mul_nonneg wp ep)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (slice_near194 p a s e r K bp read) wp)
      (mul_le_mul_of_nonneg_left sz (mul_nonneg wp ep))).trans_eq (by unfold w N; ring)
  refine (stack_mono194 (fun i => layer_size_nonneg _) (fun i =>
    chart_size194 p a s (∑ q ∈ others194 k l,A q i))).trans ?_
  rw [stack_mul194 (pow_nonneg cp _)]
  refine (mul_le_mul_of_nonneg_left ((stack_mono194 (fun i => layer_size_nonneg _)
    (fun i => size_sum194 (others194 k l) (fun q => A q i))).trans
    ((stack_sum194 _ (fun q i => layerSize (A q i))).trans (sum_le_sum each)))
    (pow_nonneg cp _)).trans_eq ?_
  rw [←sum_mul]
  unfold cost194 budget194 N E
  ring

end
end SlabHeat3D.EulerSum
