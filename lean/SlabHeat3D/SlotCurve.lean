import SlabHeat3D.ComplexSlotFrame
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
local notation "H" => Lp ℂ 2 G
variable {k : ℕ}
local notation "Frame" => GradeFrame (n:=n) (M:=M) hν hg he

local notation "co" => complexCoordinates hν hg he
local notation "Y" => complexObservable hν hg he
local notation "E" => ComplexSlots J (2*k+4)
local notation "Z" => layerInput hν hg he
local notation "Dt" => layerSlope hν hg he
local notation "Hi" => layerUp hν hg he

def slotCurve (B : ℝ) (b : Frame k) (U : Matrix I I ℝ)
    (x y : ℝ → E) (cx : Continuous x) (cy : Continuous y)
    (dx : ∀ t, HasDerivAt x (y t) t) (z : x 0=0) :
    GradeCurve (n:=n) (M:=M) hν hg he B k where
  size := b.size
  a := b.a
  degree := b.degree
  grade := frame_grade hν hg he b
  c := fun j t => co b U (x t) j
  d := fun j t => co b U (y t) j
  cont := fun j => ((continuous_apply j).comp ((co b U).continuous.comp cx)).continuousOn
  slope := fun j => ((continuous_apply j).comp ((co b U).continuous.comp cy)).continuousOn
  deriv := fun j t _ => hasDerivAt_pi.mp ((co b U).hasFDerivAt.comp_hasDerivAt t (dx t)) j
  initial := fun j => by rw [z,map_zero]; rfl

theorem slot_curve_input (B : ℝ) (b : Frame k) (U : Matrix I I ℝ)
    (x y : ℝ → E) (cx : Continuous x) (cy : Continuous y)
    (dx : ∀ t, HasDerivAt x (y t) t) (z : x 0=0) (t : ℝ) :
    Z (slotCurve hν hg he B b U x y cx cy dx z) t=Y U (x t) := by
  rw [←complex_coordinates_lift hν hg he b,frame_lift_apply]
  rfl

theorem slot_curve_slope (B : ℝ) (b : Frame k) (U : Matrix I I ℝ)
    (x y : ℝ → E) (cx : Continuous x) (cy : Continuous y)
    (dx : ∀ t, HasDerivAt x (y t) t) (z : x 0=0) (t : ℝ) :
    Dt (slotCurve hν hg he B b U x y cx cy dx z) t=Y U (y t) := by
  rw [←complex_coordinates_lift hν hg he b,frame_lift_apply]
  rfl

theorem slot_curve_rise (hn : 0<n) (B : ℝ) (b : Frame k) (U : Matrix I I ℝ)
    (x y : ℝ → E) (cx : Continuous x) (cy : Continuous y)
    (dx : ∀ t, HasDerivAt x (y t) t) (z : x 0=0)
    (A : Matrix I I ℝ) (h : A*U=1) (t : ℝ) :
    Hi (slotCurve hν hg he B b U x y cx cy dx z) t=ε • Y U (complexRaise A (x t)) := by
  let c := physicalGradeFrame (n:=n) (M:=M) hν hg he (k+1)
  have e := frame_ascent_exact hν hg he b c (co b U (x t))
  rw [complex_frame_ascent hν hg he hn b c U A h] at e
  have m (u : Fin c.size → ℂ) : frameLift hν hg he c (ε • u)=ε • frameLift hν hg he c u :=
    ((frameLift hν hg he c).restrictScalars ℝ).map_smul ε u
  rw [m,complex_coordinates_lift] at e
  exact e.symm

def complexObservableMap (b : Frame k) (U : Matrix I I ℝ) : E →L[ℝ] H :=
  ((frameLift hν hg he b).restrictScalars ℝ).comp (co b U)

theorem complex_observable_apply (b : Frame k) (U : Matrix I I ℝ) (x : E) :
    complexObservableMap hν hg he b U x=Y U x :=
  complex_coordinates_lift hν hg he b U x

end
end SlabHeat3D
