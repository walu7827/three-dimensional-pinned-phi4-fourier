import SlabHeat3D.TimeResolvent
import SlabHeat3D.TimeExchange
import SlabHeat3D.TimeWeak
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

variable {B : ℝ}

/-- The prescribed test of (118) depends only on the face weight and transport. -/
def prescribedTest (p : 0<ν) (ℓ α δ B : ℝ) :=
  timeResolvent p ℓ (ℓ*B) true (faceWeightVector p ℓ α δ B)

/-- The a=1 Duhamel solution. Identification with the bath reading uses R1 (11). -/
def drivenTime (p : 0<ν) (ℓ B : ℝ) :=
  timeResolvent p ℓ (ℓ*B) false (timeFree p ℓ B)

theorem prescribed_test_eq (p : 0<ν) (hl : 0<ℓ) (hb : 0≤B) (α δ : ℝ) :
    (1+timeVolterra p ℓ (ℓ*B) true) (prescribedTest p ℓ α δ B)=faceWeightVector p ℓ α δ B :=
  DFunLike.congr_fun (time_resolvent_right p ℓ (mul_nonneg hl.le hb) true) _

theorem driven_time_eq (p : 0<ν) (hl : 0<ℓ) (hb : 0≤B) :
    (1+timeVolterra p ℓ (ℓ*B) false) (drivenTime p ℓ B)=timeFree p ℓ B :=
  DFunLike.congr_fun (time_resolvent_right p ℓ (mul_nonneg hl.le hb) false) _

private theorem test_read (p : 0<ν) (hl : 0<ℓ) (hb : 0≤B) (α δ : ℝ)
    (g : ParityTimeSpace (ℓ*B)) :
    timeDual (prescribedTest p ℓ α δ B) ((1+timeVolterra p ℓ (ℓ*B) false) g)=
      parityTimePair (faceWeightVector p ℓ α δ B) g := by
  let f := prescribedTest p ℓ α δ B
  have e : f+timeVolterra p ℓ (ℓ*B) true f=faceWeightVector p ℓ α δ B :=
    prescribed_test_eq p hl hb α δ
  have b := (time_volterra_pair p hl f g).symm
  calc
    _ = timeDual f g + timeDual f (timeVolterra p ℓ (ℓ*B) false g) := map_add (timeDual f) _ _
    _ = timeDual g f + timeDual g (timeVolterra p ℓ (ℓ*B) true f) :=
      congrArg₂ (·+·) (time_pair_flip f g) (b.trans (time_pair_flip _ _))
    _ = timeDual g (faceWeightVector p ℓ α δ B) :=
      (map_add (timeDual g) _ _).symm.trans (congrArg (timeDual g) e)
    _ = _ := time_pair_flip _ _

/-- Exact cancellation behind (119), for the same two vectors as in (116)
and (117). Applying the microscopic return formula still requires the fixed
smooth product approximation. No return is evaluated on the limiting test. -/
theorem prescribed_test_cancel (p : 0<ν) (hl : 0<ℓ) (hb : 0≤B) (α δ : ℝ)
    {y : ℝ → H} (c : ContinuousOn y (Ici 0)) :
    parityTimePair (prescribedTest p ℓ α δ B) (parityWeakVector p ℓ B c)=
      parityTimePair (faceWeightVector p ℓ α δ B) (parityTimeResponse (ℓ*B) c)-
      parityTimePair (faceWeightVector p ℓ α δ B) (drivenTime p ℓ B) := by
  let D := timeDual (prescribedTest p ℓ α δ B)
  refine (congrArg D (weak_vector_volterra p hl B c)).trans ((map_sub D _ _).trans ?_)
  exact congrArg₂ (·-·) (test_read p hl hb α δ _)
    ((congrArg D (driven_time_eq p hl hb).symm).trans (test_read p hl hb α δ _))

end
end SlabHeat3D
