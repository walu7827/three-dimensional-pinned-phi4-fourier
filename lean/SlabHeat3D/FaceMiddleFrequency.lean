import SlabHeat3D.FaceCorrelationGap
import SlabHeat3D.FaceMiddleClock
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "Q" => (fun x : Ph => (sigma (Prod.snd x):ℂ))
local notation "N" => ((n:ℂ)+1)

include hn

/-- R13 after (112). The prefactor is the number of layers N=n+1.
Both correlations on the left retain the R1 area normalization. -/
theorem face_middle_normalization {z δ L : ℝ} (hz : 0<z) (hd : 0<δ) (hl : δ≤L) :
    middleReading z (δ*n) (L*n) (faceCorrelationGap W ν ε)=
      N*∫ t in Ioi 0,faceRecordClock n z δ L (t/n)*
        (preparedSourcePair ν ε Q t-harmonicSourcePair ν ε W Q t) := by
  rw [face_middle_clock hn hz hd hl (face_gap_continuous hν he hs hn),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [face_correlation_gap hν he hs (le_of_lt (show 0<t from ht)),mul_left_comm]

/-- R11 (88) and the face instance of R13 (112) give the original
middle-window loss with the full, unprojected return. No density or
Fourier inversion hypothesis remains. -/
theorem face_middle_frequency {z δ L : ℝ} (hz : 0<z) (hd : 0<δ) (hl : δ≤L) :
    let F := fun η => energyAppellTensor W ρ (halfSlots (faceHessian W (η/n)))
    let r := fun η => faceAngularDensity n z δ L η*
      sourceFrequencyReturn W C ν ε (L*n) (η/n) (F η)
    Integrable r ∧ middleReading z (δ*n) (L*n) (faceCorrelationGap W ν ε)=N*∫ η,r η := by
  obtain ⟨i,e⟩ := face_source_frequency (M:=M) hν he hs hn z hd hl
    (face_angular_integrable n hz.le hd hl) (face_angular_inversion n hz.le hd hl)
  exact ⟨i,(face_middle_normalization (M:=M) hν he hs hn hz hd hl).trans (congrArg (N*·) e)⟩

end
end SlabHeat3D
