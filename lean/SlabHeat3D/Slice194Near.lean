import SlabHeat3D.Slice194Norm
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {l d : ℕ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "V" => slabVolume n M
local notation "C" => forwardCost ν 1
local notation "X" => ComplexSlots (SlabCoord (Site n M)) (l+1)
open Fin.CommRing

/-- The original two marked legs remain among the undifferentiated
slots. Only these slots undergo the chart change. -/
theorem slice_trace194 (e : MarkLayout l d) (u : RelativeStep) (b c : Bool) (K : X) :
    let A := pick194 (shortChart U) b
    let B := pick194 (shortChart U) c
    let w := shift192 n M u
    let T := fun y : Fin (l+1) → J => chartAction194 U (headSlices K (y 0)) (slotTail y)
    cMass (trace194 (skipMark e) u b c T)≤
      (C^d)^2*cMass (test194 (skipMark e) A B (Equiv.refl _) w K) := by
  intro A B w T
  unfold cMass
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,slot_sum_head,slot_sum_head
    (fun z => ∑ x,‖test194 (skipMark e) A B (Equiv.refl _) w K (z,x)‖^2),mul_sum]
  apply sum_le_sum
  intro i _
  have v := pow_le_pow_left₀ (coeff_nonneg _) (chart_trace194 p a s e u b c (headSlices K i)) 2
  rw [mul_pow,c_length_sq,c_length_sq,cMass,cMass,Fintype.sum_prod_type,Fintype.sum_prod_type] at v
  simpa only [trace194,test194,T,put_skip,slot_head_cons,slot_tail_cons,headSlices,A,B,w] using v

theorem slice_near194 (e : MarkLayout l d) (r : ℕ) (K : X) {b : ℝ} (bp : 0≤b)
    (read : Reads194 U K (d+1) b) :
    stack194 (fun i => layerSize (near194 e r (chartAction194 U (headSlices K i))))≤
      Real.sqrt (count194 r)*(C^d*b) := by
  let T := fun y : Fin (l+1) → J => chartAction194 U (headSlices K (y 0)) (slotTail y)
  have cp := zero_le_one.trans (forward_cost_one (ν:=ν) (show (0:ℝ)≤1 from zero_le_one))
  have vp : 0<V := slab_volume_pos
  have eq : (∑ i,cMass (near194 e r (chartAction194 U (headSlices K i))))=
      cMass (near194 (skipMark e) r T) := by
    unfold cMass
    rw [slot_sum_head]
    simp only [near194,T,slot_head_cons,slot_tail_cons]
    simp [skipMark,slotCons]
  apply (sq_le_sq₀ (stack_pos194 _) (by positivity)).mp
  rw [stack_layer194,eq,div_le_iff₀ vp,mul_pow,Real.sq_sqrt (by positivity),mul_assoc]
  apply near_mass194
  intro u i j
  refine (slice_trace194 p a s e u i j K).trans ?_
  have t := pow_le_pow_left₀ (coeff_nonneg _)
    ((div_le_iff₀ (Real.sqrt_pos.mpr vp)).mp (read (skipMark e) u i j)) 2
  rw [c_length_sq,mul_pow,Real.sq_sqrt vp.le] at t
  exact (mul_le_mul_of_nonneg_left t (sq_nonneg (C^d))).trans_eq (by ring)

end
end SlabHeat3D.EulerSum
