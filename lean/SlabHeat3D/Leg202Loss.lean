import SlabHeat3D.Leg202Rest
import SlabHeat3D.Leg202Adjoint
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "X" => ComplexSlots J (k+1)
local notation "P" => propMatrix192

theorem prop_norm202 {t : ℝ} (ht : 0≤t) : ‖P U t‖≤1 :=
  op192 zero_le_one (coefficient_array_contract p zero_le_one a s ht)

theorem add_size202 (x y : X) : layerSize (x+y)≤layerSize x+layerSize y := by
  unfold layerSize
  rw [←add_div]
  exact div_le_div_of_nonneg_right (coeff_add _ _) (Real.sqrt_nonneg _)

/-- The paper's comparison of quadratic forms on x. The gap between
the one-slot and full losses is the contraction on the other slots. -/
theorem loss202 {t : ℝ} (ht : 0≤t) (h : Fin (k+1)) (x : X) :
    let D := P U t
    let y := leg194 D h x
    cMass (x-leg194 Dᵀ h y)≤cMass x-cMass y ∧
      cMass x-cMass y≤cMass x-cMass (propagateSlots U t x) := by
  refine ⟨defect202 (prop_norm202 p a s ht) h x,sub_le_sub_left ?_ _⟩
  rw [←full202 U t h,←leg_comm202]
  exact rest_mass202 p a s ht h _

private theorem gap202 (x y z : X) (hy : cMass y≤cMass x)
    (hz : cMass z≤cMass x-cMass y) :
    layerSize z≤Real.sqrt (2*layerSize x*layerSize (y-x)) := by
  have q : layerSize z^2≤layerSize x^2-layerSize y^2 := by
    unfold layerSize
    simp only [div_pow,c_length_sq,←sub_div]
    exact div_le_div_of_nonneg_right hz (sq_nonneg _)
  have le : layerSize y≤layerSize x :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hy) (Real.sqrt_nonneg _)
  have r : layerSize x-layerSize y≤layerSize (y-x) := by
    have u := sub201 y (y-x)
    rw [sub_sub_cancel] at u
    linarith
  apply Real.le_sqrt_of_sq_le
  refine q.trans ?_
  rw [sq_sub_sq]
  exact mul_le_mul (by linarith) r (sub_nonneg.mpr le)
    (mul_nonneg (by norm_num) (layer_size_nonneg _))

/-- Apply the adjoint to the full propagation. Commute it past all
other slots and charge their contraction against the one-slot defect. -/
theorem replace202 {t : ℝ} (ht : 0≤t) (h : Fin (k+1)) (x : X) :
    let e := layerSize (propagateSlots U t x-x)
    layerSize (rest202 U t h x-leg194 (P U t)ᵀ h x)≤Real.sqrt (2*layerSize x*e)+e := by
  let D := P U t
  let y := propagateSlots U t x
  let z := x-leg194 Dᵀ h (leg194 D h x)
  have l := loss202 p a s ht h x
  have u := gap202 x y z (propagate_contract p zero_le_one a s ht x) (l.1.trans l.2)
  have eq : rest202 U t h x-leg194 Dᵀ h x=
      rest202 U t h z+leg194 Dᵀ h (y-x) := by
    unfold z y D
    rw [rest_sub202,leg_comm202,leg_comm202,full202,leg_sub202]
    abel
  rw [eq]
  refine (add_size202 _ _).trans (add_le_add (le_trans ?_ u) ?_)
  · exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (rest_mass202 p a s ht h z))
      (Real.sqrt_nonneg _)
  · exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
      (leg_contract202 ((transpose_norm192 D).le.trans (prop_norm202 p a s ht)) h _))
      (Real.sqrt_nonneg _)

end
end SlabHeat3D.EulerSum
