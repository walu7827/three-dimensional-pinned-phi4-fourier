import SlabHeat3D.SlotLinearity
import SlabHeat3D.ComplexSlots
import SlabHeat3D.GradeTower
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
variable {k : ℕ}
local notation "Frame" => GradeFrame (n:=n) (M:=M) hν hg he
local notation "O" => slotObservable hν hg he

local notation "co" => slotCoordinates hν hg he

def complexCoordinates (b : Frame k) (U : Matrix I I ℝ) :
    ComplexSlots J (2*k+4) →L[ℝ] (Fin b.size → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => co b U (Complex.re ∘ a)+Complex.I • co b U (Complex.im ∘ a)
    map_add' := by
      intro a c
      have r : Complex.re ∘ (a+c)=Complex.re ∘ a+Complex.re ∘ c := rfl
      have s : Complex.im ∘ (a+c)=Complex.im ∘ a+Complex.im ∘ c := rfl
      rw [r,s,slot_coordinates_add,slot_coordinates_add,smul_add]
      abel
    map_smul' := by
      intro t a
      have r : Complex.re ∘ (t • a)=t • (Complex.re ∘ a) := by
        funext i; exact Complex.reCLM.map_smul t (a i)
      have s : Complex.im ∘ (t • a)=t • (Complex.im ∘ a) := by
        funext i; exact Complex.imCLM.map_smul t (a i)
      rw [r,s,slot_coordinates_scale,slot_coordinates_scale,smul_comm Complex.I t]
      exact (smul_add t _ _).symm
  }

def complexObservable (U : Matrix I I ℝ) (a : ComplexSlots J (d+2)) : Lp ℂ 2 G :=
  Complex.ofRealCLM.compLpL 2 G (O U (Complex.re ∘ a)).val+
    Complex.I • Complex.ofRealCLM.compLpL 2 G (O U (Complex.im ∘ a)).val

theorem complex_coordinates_apply (b : Frame k) (U : Matrix I I ℝ) (a : ComplexSlots J (2*k+4)) :
    complexCoordinates hν hg he b U a=
      co b U (Complex.re ∘ a)+Complex.I • co b U (Complex.im ∘ a) := rfl

theorem complex_coordinates_lift (b : Frame k) (U : Matrix I I ℝ) (a : ComplexSlots J (2*k+4)) :
    frameLift hν hg he b (complexCoordinates hν hg he b U a)=complexObservable hν hg he U a := by
  rw [complex_coordinates_apply,map_add,map_smul,slot_coordinates_lift,slot_coordinates_lift]
  rfl

theorem complex_frame_ascent (hn : 0<n) (b : Frame k) (c : Frame (k+1))
    (U A : Matrix I I ℝ) (h : A*U=1) (a : ComplexSlots J (2*k+4)) :
    frameAscent hν hg he b c (complexCoordinates hν hg he b U a)=
      ε • complexCoordinates hν hg he c U (complexRaise A a) := by
  rw [complex_coordinates_apply,complex_coordinates_apply,map_add,map_smul,
    slot_frame_ascent hν hg he hn b c U A h,slot_frame_ascent hν hg he hn b c U A h,
    complex_raise_re,complex_raise_im,smul_add,smul_comm Complex.I ε]

end
end SlabHeat3D
