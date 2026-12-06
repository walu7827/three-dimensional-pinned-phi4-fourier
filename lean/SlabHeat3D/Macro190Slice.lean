import SlabHeat3D.Right154Middle
import SlabHeat3D.PacketDensityInput
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

local notation "Quad" => J → J → ℂ

def slice190 (T : ℝ) (A : ℝ → Quad) :=
  densitySlice p zero_le_one a s (fun _ => 1) (fun η => halfSlots (A η)) T

/-- Keep integrability in frequency until all terms of a prescribed
list have been added. The time bounds are on the combined integral. -/
structure Bounds190 (B C e : ℝ) (A : ℝ → Quad) : Prop where
  slices : ∀ t,Integrable (fun η => slice190 p a s (B*n) A η t)
  time : TimeDensityBounds B n C e (time148 p a s (B*n) A)

theorem slice190_mix (hn : 0<n) {T : ℝ} (ht : 0≤T) (A D : ℝ → Quad) (c : ℂ)
    (η t : ℝ) :
    slice190 p a s T (fun y => A y+c • D y) η t=
      slice190 p a s T A η t+c*slice190 p a s T D η t := by
  let R := complexRaiseMap (k:=1) U⁻¹
  have h : halfSlots (A η+c • D η)=halfSlots (A η)+c • halfSlots (D η) := by
    funext v
    simp only [halfSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have q (X Y : ComplexSlots J 2) :
      complexRaise U⁻¹ (X+c • Y)=complexRaise U⁻¹ X+c • complexRaise U⁻¹ Y := by
    change R (X+c • Y)=R X+c • R Y
    rw [map_add,map_smul]
  have r (X Y : ComplexSlots J 4) :
      propagateSlots U t (X+Y)=propagateSlots U t X+propagateSlots U t Y := by
    funext v
    simp only [propagateSlots,Pi.add_apply,mul_add,sum_add_distrib]
  simp only [slice190,density_slice_eq p zero_le_one a hn s _ _ ht,h,q,r,
    propagate_smul_slots,map_add,map_smul,smul_eq_mul]
  ring

theorem slice190_weight (hn : 0<n) {T : ℝ} (ht : 0≤T) (b : ℝ → ℂ)
    (A : ℝ → Quad) (η t : ℝ) :
    slice190 p a s T (fun y => b y • A y) η t=
      densitySlice p zero_le_one a s b (fun y => halfSlots (A y)) T η t := by
  have h : halfSlots (b η • A η)=b η • halfSlots (A η) := by
    funext v
    simp only [halfSlots,Pi.smul_apply,smul_eq_mul]
    ring
  have q (X : ComplexSlots J 2) :
      complexRaise U⁻¹ (b η • X)=b η • complexRaise U⁻¹ X :=
    map_smul (complexRaiseMap (k:=1) U⁻¹) _ _
  rw [slice190,density_slice_eq p zero_le_one a hn s _ _ ht,
    density_slice_eq p zero_le_one a hn s _ _ ht,h,q,propagate_smul_slots,map_smul,smul_eq_mul]
  simp only [raisedReadMap,LinearMap.smul_apply,smul_eq_mul,one_mul]

end
end SlabHeat3D.EulerSum
