import SlabHeat3D.SlotCurve
import SlabHeat3D.SlotDrive
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "E" => SlotLevel n M k
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "N" => (n:ℝ)
local notation "Y" => complexObservable hν hg he
local notation "Z" => layerInput hν hg he
local notation "Dt" => layerSlope hν hg he
local notation "Hi" => layerUp hν hg he
local notation "basisG" => physicalGradeFrame (n:=n) (M:=M) hν hg he

def slotTower (B : ℝ) (U A : Matrix I I ℝ)
    (D : ∀ i, E i →L[ℝ] E i) (f : ℝ → E 0) (hf : Continuous f) (i : ℕ) :
    GradeCurve (n:=n) (M:=M) hν hg he B (k+i) :=
  slotCurve hν hg he B (basisG (k+i)) U (slotState A ε D f i)
    (fun t => D i (slotState A ε D f i t)+slotDrive A ε D f i t)
    (slot_state_cont A ε D f hf i)
    (((D i).continuous.comp (slot_state_cont A ε D f hf i)).add (slot_drive_cont A ε D f hf i))
    (slot_state_derivative A ε D f hf i) (slot_state_initial A ε D f i)

local notation "tower" => slotTower hν hg he

theorem energy_curve_cont (U : Matrix I I ℝ) {x : ℝ → ComplexSlots (SlabCoord I) (2*k+4)}
    (c : Continuous x) : Continuous (fun t => Y U (x t)) := by
  have e := (complexObservableMap hν hg he (basisG k) U).continuous.comp c
  simpa only [Function.comp_def,complex_observable_apply] using e

theorem slot_tower_input (B : ℝ) (U A : Matrix I I ℝ)
    (D : ∀ i, E i →L[ℝ] E i) (f : ℝ → E 0) (hf : Continuous f) (i : ℕ) (t : ℝ) :
    Z (tower B U A D f hf i) t=Y U (slotState A ε D f i t) :=
  slot_curve_input hν hg he _ _ _ _ _ _ _ _ _ t

theorem slot_tower_rise (hn : 0<n) (B : ℝ) (U A : Matrix I I ℝ)
    (D : ∀ i, E i →L[ℝ] E i) (f : ℝ → E 0) (hf : Continuous f) (h : A*U=1) (i : ℕ) (t : ℝ) :
    Hi (tower B U A D f hf i) t=ε • Y U (complexRaise A (slotState A ε D f i t)) :=
  slot_curve_rise hν hg he hn _ _ _ _ _ _ _ _ _ A h t

theorem slot_tower_derivative (B : ℝ) (U A : Matrix I I ℝ)
    (D : ∀ i, E i →L[ℝ] E i) (f : ℝ → E 0) (hf : Continuous f) (i : ℕ) (t : ℝ) :
    Dt (tower B U A D f hf i) t=
      Y U (slotDrive A ε D f i t)+Y U (D i (slotState A ε D f i t)) := by
  unfold slotTower
  rw [slot_curve_slope,←complex_observable_apply hν hg he (basisG (k+i)),map_add,
    complex_observable_apply,complex_observable_apply,add_comm]

theorem slot_tower_step (hn : 0<n) (B : ℝ) (U A : Matrix I I ℝ)
    (D : ∀ i, E i →L[ℝ] E i) (f : ℝ → E 0) (hf : Continuous f) (h : A*U=1) (i : ℕ) (t : ℝ) :
    Dt (tower B U A D f hf (i+1)) t=
      N • Hi (tower B U A D f hf i) t+Y U (D (i+1) (slotState A ε D f (i+1) t)) := by
  rw [slot_tower_derivative,slot_drive_next,slot_tower_rise hν hg he hn B U A D f hf h,
    smul_smul,←complex_observable_apply hν hg he (basisG (k+(i+1))),map_smul,
    complex_observable_apply]

end
end SlabHeat3D
