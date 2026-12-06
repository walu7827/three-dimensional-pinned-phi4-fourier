import SlabHeat3D.Triple218Six
import SlabHeat3D.Matrix197Cube
import SlabHeat3D.Matrix197Perm
import SlabHeat3D.Birth215Tensor
import SlabHeat3D.Near196Read
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "G" => Matrix J J ℝ
local notation "X" => ComplexSlots J (k+1)

/-- One integrand in R24 (218), before the time shift and the small
one-body correction are removed. D acts on every slot. -/
def newAction218 (B : Mat) (D : G) (x : X) :=
  newReturn218 B k (tensor214 D (rawRise B⁻¹ (symSlots x)))

/-- The three new slots give a cube at the common site. All other
slots still propagate with the very same D. -/
theorem new_cube218 (B : Mat) (D : G) (x : X) :
    newAction218 B D x=((k:ℂ)+1) • symSlots (∑ i : I,fun v =>
      ∑ p : I,(siteReadingRow B⁻¹ true p (v 0):ℂ)*
        ((((energyPositionRow B⁻¹ p ⬝ᵥ (D *ᵥ energyPositionRow B⁻¹ i)):ℝ):ℂ)^3*
          tensor214 D (complexMomentumSlice (symSlots x) i) (slotTail v))) := by
  change ((k:ℂ)+1) • return197 B true (Equiv.refl _) (tensor214 D (rawRise B⁻¹ (symSlots x)))=_
  rw [tensor_raw215,map_sum]
  simp only [return197,LinearMap.coe_mk,AddHom.coe_mk,←sym_slots_sum]
  congr 2
  apply sum_congr rfl
  intro i _
  funext v
  simp only [send197,triple_cube197]

/-- Once D has been replaced by the harmonic propagator, this is exactly
the sum over return positions in R22 (197). -/
theorem new_harmonic218 (B : Mat) (t : ℝ) (x : X) :
    newAction218 B (coefficientEntry B t) x=action197 B t true (symSlots x) := by
  have h (σ : Equiv.Perm (Fin (k+1))) : symSlots x ∘ slotPerm σ=symSlots x :=
    funext (sym_mem196 x σ)
  have eq := average_action197 B t true (symSlots x)
  simp_rw [h] at eq
  rw [sym_slots_fixed h,sum_const,card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ,
    Nat.cast_add,Nat.cast_one] at eq
  change ((k:ℂ)+1) • return197 B true (Equiv.refl _) (propagateSlots B t (rawRise B⁻¹ (symSlots x)))=_
  rw [return_rise197,eq]

end
end SlabHeat3D.EulerSum
