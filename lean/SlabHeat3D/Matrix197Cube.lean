import SlabHeat3D.Matrix197Kernel
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord S
local notation "Mat" => Matrix S S ℝ
local notation "U" => ComplexSlots J (k+1)

theorem triple_cube197 (B : Mat) (a : J → ℝ) (X : ComplexSlots J k) (v : Fin k → J) (p : S) :
    triple197 B (Equiv.refl _) (attachThree a X) v p=
      ((energyPositionRow B⁻¹ p ⬝ᵥ a:ℝ):ℂ)^3*X v := by
  rw [pow_succ,sq,dotProduct,Complex.ofReal_sum,Finset.sum_mul]
  simp only [triple197,attachThree,attachLeg,Complex.ofReal_mul]
  simp only [sum_mul,mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  change _ * ((a x:ℂ)*((a y:ℂ)*((a z:ℂ)*X v)))=_
  ring

/-- A single birth site contributes the cube of the two-time position
covariance. All untouched legs retain the propagation at the same time. -/
theorem return_rise197 (B : Mat) (t : ℝ) (b : Bool) (X : U) :
    return197 B b (Equiv.refl _) (propagateSlots B t (rawRise B⁻¹ X))=
      symSlots (leg197 B t b 0 X) := by
  rw [rawRise,propagate_sum,map_sum]
  simp_rw [propagate_three]
  change (∑ i,symSlots (send197 B b (triple197 B (Equiv.refl _)
    (attachThree (oneCoefficientFlow B t (energyPositionRow B⁻¹ i))
      (propagateSlots B t (complexMomentumSlice X i))))))=_
  rw [←sym_slots_sum]
  congr 1
  funext v
  rw [head197,Finset.sum_apply]
  apply sum_congr rfl; intro i _
  change send197 _ _ _ _=(∑ p,siteReadingRow B⁻¹ b p (v 0)*positionReading B B⁻¹ t p i^3:ℝ) *
    propagateSlots B t (complexMomentumSlice X i) (slotTail v)
  simp only [send197,triple_cube197,positionReading,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_pow,sum_mul,mul_assoc]

end
end SlabHeat3D.EulerSum
