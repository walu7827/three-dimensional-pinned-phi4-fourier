import SlabHeat3D.Crossing232Leg
import SlabHeat3D.BarePeriodicRoot
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
variable {ν ℓ T : ℝ} (p : 0<ν) (hl : 0<ℓ)
local notation "ρ" => cellLaw.prod waveLaw
local notation "μ(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)

/-- The two symbols in R25 (231), in normalized position. -/
def storage231 (x : PacketPoint) : ℂ := ↑(1/2-x.1 : ℝ)
def current231 (ν : ℝ) (x : PacketPoint) : ℂ :=
  ↑((fourier 1 x.2.1).im/bareFrequency ν x : ℝ)

def turn232 (x : PacketPoint) : PacketPoint := (x.1,reflectNormal x.2)

theorem storage_cont231 : Continuous storage231 := by unfold storage231; fun_prop

theorem turn_cont232 : Continuous turn232 := by unfold turn232 reflectNormal; fun_prop

include p in
theorem current_cont231 : Continuous (current231 ν) := by
  apply Complex.continuous_ofReal.comp
  exact Continuous.div (by fun_prop) (show Continuous (bareFrequency ν) by
    unfold bareFrequency limitingNormalMass; fun_prop) (fun x => (bare_frequency_pos p x).ne')

theorem current_coe231 (ν X k : ℝ) (y z : WaveCircle) :
    current231 ν (X,(k:WaveCircle),y,z) =
      ((Real.sin k/bandFrequency (limitingNormalMass ν y z) k:ℝ):ℂ) := by
  have h := normal_carrier (n:=1) (Fin.last 1) k
  simp only [Fin.val_last,Nat.cast_one,one_mul] at h
  simp only [current231,bareFrequency,bandFrequency,h,Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_re]

open private end_side from SlabHeat3D.ExitGeometry

theorem leg_current232 (ν X k : ℝ) (y z : WaveCircle) (hk : Real.sin k≠0) (j : ℕ) :
    current231 ν (turn232 (X,(((-1:ℝ)^j*k:ℝ):WaveCircle),y,z)) =
      impactSign (imageWall (firstWall true k) j)*(normalTravel (limitingNormalMass ν y z) k:ℂ) := by
  let b := (-1:ℝ)^j*k
  change current231 ν (X,-(b:WaveCircle),y,z)=_
  rw [←AddCircle.coe_neg,current_coe231,←end_side hk j]
  have e : impactSign (firstWall true b) = -(waveSign (firstWall true b):ℂ) := by
    cases firstWall true b <;> simp [impactSign,waveSign]
  have h : Real.sin b=waveSign (firstWall true b)*|Real.sin b| := by
    have v := first_wall_sign true b
    rw [show waveSign true=1 from rfl,one_mul] at v
    rw [←v,←mul_assoc,←sq,wave_sign_sq,one_mul]
  rw [e,←return_travel _ k j,Real.sin_neg]
  change _ = _ * (normalTravel _ b:ℂ)
  simp only [bandFrequency,normalTravel,Real.cos_neg,Complex.ofReal_div,Complex.ofReal_neg]
  rw [show -(Real.sin b:ℂ)= -(waveSign (firstWall true b):ℂ)*((|Real.sin b|:ℝ):ℂ) from by
    rw [neg_mul,←Complex.ofReal_mul,←h] ]
  ring

theorem leg_span232 {k : ℝ} (hk : Real.sin k≠0) :
    firstWall false k= !(firstWall true k) ∧
    firstSpan (firstWall false k) (if firstWall true k then 1 else 0)=1 := by
  have v : firstWall false k= !(firstWall true k) := by
    simpa [imageWall] using return_wall true hk 0
  refine ⟨v,?_⟩
  rw [v]
  cases firstWall true k <;> norm_num [firstSpan]

theorem image_flip232 (w : Bool) (j : ℕ) :
    imageWall (!w) j = !(imageWall w j) := by
  induction j with
  | zero => rfl
  | succ j h => simp only [imageWall,h]

end
end SlabHeat3D
