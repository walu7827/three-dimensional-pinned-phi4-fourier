import SlabHeat3D.PhysicalWeakReturn
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "K" => Lp ℂ 2 waveLaw
variable {ν ℓ : ℝ}

/-- The three generators in R13 §1. Only the normal reflection exchanges the walls. -/
def axisWave : Option Bool → SlabWave → SlabWave
  | none => reflectNormal
  | some true => fun k => (k.1,-k.2.1,k.2.2)
  | some false => fun k => (k.1,k.2.1,-k.2.2)

def axisPosition : Option Bool → ℝ → ℝ
  | none => fun X => 1-X
  | some _ => id

def axisPoint (i : Option Bool) (x : PacketPoint) : PacketPoint :=
  (axisPosition i x.1,axisWave i x.2)

def axisSign : Option Bool → ℂ
  | none => -1
  | some _ => 1

theorem axis_wave_law (i : Option Bool) : MeasurePreserving (axisWave i) waveLaw waveLaw := by
  have n : MeasurePreserving Neg.neg waveHaar waveHaar := by
    unfold waveHaar
    exact Measure.measurePreserving_neg _
  have e := MeasurePreserving.id waveHaar
  rcases i with _|(_|_)
  · exact n.prod (e.prod e)
  · exact e.prod (e.prod n)
  · exact e.prod (n.prod e)

theorem axis_position_law (i : Option Bool) : MeasurePreserving (axisPosition i) cellLaw cellLaw := by
  cases i
  · have e : (fun x : ℝ => 1-x) ⁻¹' Ico 0 1=Ioc 0 1 := by
      ext x
      simp only [mem_preimage,mem_Ico,mem_Ioc]
      constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
    have h := (Measure.measurePreserving_sub_left volume (1:ℝ)).restrict_preimage
      (measurableSet_Ico (a:=0) (b:=1))
    rw [e,←Measure.restrict_congr_set Ico_ae_eq_Ioc] at h
    exact h
  · exact MeasurePreserving.id _

theorem axis_point_law (i : Option Bool) : MeasurePreserving (axisPoint i) μ μ :=
  (axis_position_law i).prod (axis_wave_law i)

theorem axis_wave_twice (i : Option Bool) : Function.Involutive (axisWave i) := by
  intro k
  rcases i with _|(_|_) <;> simp [axisWave,reflectNormal]

theorem axis_twice (i : Option Bool) : Function.Involutive (axisPoint i) := by
  intro x
  cases i <;> simp [axisPoint,axisPosition,axis_wave_twice _ _]

theorem axis_comm (i j : Option Bool) (x : PacketPoint) :
    axisPoint i (axisPoint j x)=axisPoint j (axisPoint i x) := by
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> rfl

theorem axis_cos (w : WaveCircle) : (fourier 1 (-w)).re=(fourier 1 w).re := by
  have e : fourier 1 (-w)=conj (fourier 1 w) := by
    rw [fourier_apply,smul_neg]
    exact fourier_neg'
  rw [e,Complex.conj_re]

theorem axis_frequency (ν : ℝ) (i : Option Bool) (k : SlabWave) :
    bareFrequency ν (0,axisWave i k)=bareFrequency ν (0,k) := by
  rcases i with _|(_|_) <;>
    simp only [axisWave,reflectNormal,bareFrequency,limitingNormalMass,axis_cos]

end
end SlabHeat3D
