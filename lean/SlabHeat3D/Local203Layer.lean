import SlabHeat3D.Local203Static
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
local notation "G" => Matrix J J ℝ
variable {B : ℝ}
local notation "R₀" => growingWindows B n
local notation "w₀" => fun η => paperWeights R₀ (fun _ => 1) (η/n)
local notation "Y₀" => fun η => layerY U R₀ (w₀ η)
local notation "z" => ((Real.sqrt n:ℂ)⁻¹)

def slotsMap203 (D : G) : X →ₗ[ℂ] X where
  toFun x := slots203 x D
  map_add' x y := by
    change (∑ h,leg194 D h (x+y))=(∑ h,leg194 D h x)+∑ h,leg194 D h y
    funext v
    simp only [sum_apply,leg194,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c x := by
    change (∑ h,leg194 D h (c • x))=c • ∑ h,leg194 D h x
    funext v
    simp only [sum_apply,leg194,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm c]

/-- Recover the two different static terms of (199) on the original layer. -/
theorem old_eq203 (j : ℕ) (x : X) :
    slotsMap203 (old203 U ν ε j) x=
      if j=0 then (6:ℂ) • action197 U 0 false x
      else shiftMap199 (star194 U ν ε) U x := by
  change slots203 x _=_
  unfold old203
  split
  · rw [static203,map_smul]
    norm_cast
  · rw [map_neg]
    rfl

/-- The static term at l=j+1 and the return from l+1, less the
candidate single-leg sum. The common factor ε^l is restored at pairing. -/
def gap203 (B η : ℝ) (x : ComplexSlots J 2) (j : ℕ) :=
  let y : ComplexSlots J (layerPred j+3) := layerY U (growingWindows B n)
    (paperWeights (growingWindows B n) (fun _ => 1) (η/n)) x (j+1)
  let r : ComplexSlots J (layerPred j+3) := back199 p a s B η x (j+1)
  slotsMap203 (old203 U ν ε j) y-(6:ℂ) • r-
    slotsMap203 (localMatrix203 U B) y

theorem scaled203 (η : ℝ) (x : ComplexSlots J 2) (j : ℕ) :
    let v := (slabV195 U B (η/n) x j).val
    z^(j+1) • gap203 p a s B η x j=
      slots203 v (old203 U ν ε j-(6:ℝ) • kernel197 U 0 false)-
      (6:ℂ) • (next203 U (R₀ (j+1)) (η/n) v-
        slots203 v (∫ t in Icc (0:ℝ) ((B+1)*n),returnMatrix203 U t)) := by
  let v := (slabV195 U B (η/n) x j).val
  have e : z^(j+1) • back199 p a s B η x (j+1)=next203 U (R₀ (j+1)) (η/n) v := by
    rw [back199,next203,←integral_smul]
    apply integral_congr_ae
    filter_upwards with t
    change _=_ • action197 U t true (z^(j+1) • Y₀ η x (j+1))
    rw [map_smul,smul_comm]
    simp [paperWeights]
  let r : ComplexSlots J (layerPred j+3) := back199 p a s B η x (j+1)
  let y : ComplexSlots J (layerPred j+3) := Y₀ η x (j+1)
  change z^(j+1) • (slotsMap203 (old203 U ν ε j) y-(6:ℂ) • r-slotsMap203 _ y)=_
  change z^(j+1) • r=_ at e
  rw [smul_sub,smul_sub,←map_smul,←map_smul,smul_comm _ (6:ℂ),e]
  change slots203 v _- _-slots203 v (localMatrix203 U B)=_
  change slots203 v _- _-slots203 v (localMatrix203 U B)=slots203 v _-
    (6:ℂ) • (next203 U _ _ v-slots203 v _)
  rw [localMatrix203,map_sub,map_sub,map_smul,map_smul,smul_sub,
    show (6:ℂ)=((6:ℝ):ℂ) by norm_num,Complex.coe_smul,Complex.coe_smul]
  abel

end
end SlabHeat3D.EulerSum
