import SlabHeat3D.CommonCharacteristic
import SlabHeat3D.DrivenWindow
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "ρ" => Measure.prod cellLaw waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

variable {α δ B : ℝ}

/-- A representative is selected only for evaluating the reflected rays.
The averaged readings below are identical for every such selection. -/
def drivenSourceField (p : 0<ν) (ℓ B : ℝ) : ℝ × PacketPoint → ℂ :=
  Classical.choose (collision_field_exists p (drivenTime p ℓ B))

theorem driven_source_represents (p : 0<ν) (ℓ B : ℝ) :
    RepresentsCollision p (drivenTime p ℓ B) (drivenSourceField p ℓ B) :=
  Classical.choose_spec (collision_field_exists p (drivenTime p ℓ B))

theorem driven_average_independent (p : 0<ν) (hl : 0<ℓ) (ht : T≤ℓ*B)
    {F : ℝ × PacketPoint → ℂ} (e : RepresentsCollision p (drivenTime p ℓ B) F) :
    bathAverage ν (drivenExit ν ℓ F) T=
      bathAverage ν (drivenExit ν ℓ (drivenSourceField p ℓ B)) T := by
  have a := (bath_difference p hl ht e).2.trans
    (bath_difference p hl ht (driven_source_represents p ℓ B)).2.symm
  linear_combination -a

def prescribedBathGap (p : 0<ν) (ℓ α δ B : ℝ) :=
  bathWindowGap ν ℓ α δ B (drivenSourceField p ℓ B)

/-- The exact target invoked between R13 (118) and (119), with a=1.
Both averaged bath traces are taken before the y-window integration. -/
theorem prescribed_bath_target (p : 0<ν) (hl : 0<ℓ) (ha : 0<α) (hd : 0<δ) (hB : δ≤B) :
    parityTimePair (faceWeightVector p ℓ α δ B) (drivenTime p ℓ B)=
      prescribedBathGap p ℓ α δ B :=
  (driven_window_target p hl ha hd hB (driven_source_represents p ℓ B)).2

/-- The remaining step in (119) must approximate the test before using
the microscopic weak equation. The limiting test occurs only in Y here. -/
theorem prescribed_bath_cancel (p : 0<ν) (hl : 0<ℓ) (ha : 0<α) (hd : 0<δ) (hB : δ≤B)
    {y : ℝ → H} (c : ContinuousOn y (Ici 0)) :
    parityTimePair (prescribedTest p ℓ α δ B) (parityWeakVector p ℓ B c)=
      parityTimePair (faceWeightVector p ℓ α δ B) (parityTimeResponse (ℓ*B) c)-
        prescribedBathGap p ℓ α δ B := by
  rw [prescribed_test_cancel p hl (hd.le.trans hB),prescribed_bath_target p hl ha hd hB]

end
end SlabHeat3D
