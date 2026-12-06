import SlabHeat3D.Avg196Physical
import SlabHeat3D.ShortRowProduct
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix I I ℝ
local notation "Rows" => Matrix I J ℝ
local notation "X" => ComplexSlots J k
open Matrix

/-- The two reads at j of legs born at i, followed by the two position
returns at j. D carries the third propagated leg. Keep the order until
the final symmetrization. -/
def contact196 (B F G : Mat) (D : Rows) (H : I → X) :=
  ∑ j,∑ i,((F i j:ℂ)*G i j) • attachLeg (lagRow44 B false j)
    (attachLeg (lagRow44 B false j) (attachLeg (D i) (H i)))

theorem row_mass196 (D : Rows) (i : I) : legMass (D i)≤‖D‖^2 := by
  have t := array192 (le_refl ‖Dᵀ‖) (Pi.single i 1)
  simpa [legMass,transpose_norm192,Pi.single_apply,mul_ite,ite_pow] using t

private theorem frame196 (F : Mat) : ReturnFrame (fun j i => (F i j:ℂ)) ‖F‖ := by
  intro z
  have t := array_bound_complex (array192 (le_refl ‖Fᵀ‖)) z
  apply (sq_le_sq₀ (coeff_nonneg _) (mul_nonneg (norm_nonneg _) (coeff_nonneg _))).mp
  rw [c_length_sq,mul_pow,c_length_sq]
  simpa only [cMass,transpose_norm192,transpose_apply,mul_comm] using t

theorem mixed_mass196 (F G : Mat) (D : Rows) (H : I → X) :
    (∑ j,cMass (∑ i,((F i j:ℂ)*G i j) • attachLeg (D i) (H i)))≤
      (‖F‖*‖G‖)^2*(‖D‖^2*∑ i,cMass (H i)) := by
  have h := row_pointwise_frame (norm_nonneg _) (norm_nonneg _) (frame196 F) (frame196 G)
  have t (v : Fin (k+1) → J) := pow_le_pow_left₀ (coeff_nonneg _)
    (h (fun i => attachLeg (D i) (H i) v)) 2
  simp only [c_length_sq,mul_pow] at t
  have u := sum_le_sum (s:=univ) (fun v _ => t v)
  simp only [cMass,←mul_sum] at u
  rw [sum_comm,sum_comm (s:=univ (α:=Fin (k+1) → J)) (t:=univ (α:=I))] at u
  refine le_trans ?_ (u.trans ?_)
  · simp only [cMass,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    exact le_rfl
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  exact (attached_mass (D i) (H i)).trans_le
    (mul_le_mul_of_nonneg_right (row_mass196 D i) (c_mass_nonneg _))

private theorem pos_mass196 (i : I) : legMass (lagRow44 U false i)≤readingScale ν^2 := by
  have t := (row_mass196 (rowMatrix192 U 0 false) i).trans
    (pow_le_pow_left₀ (norm_nonneg (rowMatrix192 U 0 false)) (row_norm192 p a s le_rfl false) 2)
  simpa only [rowMatrix192,reading_row_zero,lagRow44,legMass] using t

theorem contact_size196 (F G : Mat) (D : Rows) (H : I → X) :
    layerSize (contact196 U F G D H)≤
      readingScale ν^2*(‖F‖*‖G‖*‖D‖)*stack194 (fun i => layerSize (H i)) := by
  let Y := fun j => ∑ i,((F i j:ℂ)*G i j) • attachLeg (D i) (H i)
  let Z := fun j => attachLeg (lagRow44 U false j) (Y j)
  have eq : contact196 U F G D H=send197 U false (fun v j => Z j v) := by
    funext v
    simp only [contact196,send197,Z,Y,lagRow44,attachLeg,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have t := send_mass197 p a s false (fun v j => Z j v)
  rw [sum_comm] at t
  have b : (∑ j,cMass (Z j))≤readingScale ν^2*∑ j,cMass (Y j) := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => (attached_mass _ _).trans_le
      (mul_le_mul_of_nonneg_right (pos_mass196 p a s j) (c_mass_nonneg _))
  have z := t.trans (mul_le_mul_of_nonneg_left
    (b.trans (mul_le_mul_of_nonneg_left (mixed_mass196 F G D H) (sq_nonneg _))) (sq_nonneg _))
  apply (sq_le_sq₀ (layer_size_nonneg _) (mul_nonneg (by positivity) (stack_pos194 _))).mp
  rw [eq,mul_pow,stack_layer194,layerSize,div_pow,c_length_sq,Real.sq_sqrt slab_volume_pos.le,
    ←mul_div_assoc]
  exact div_le_div_of_nonneg_right (z.trans_eq (by ring)) slab_volume_pos.le

end
end SlabHeat3D.EulerSum
