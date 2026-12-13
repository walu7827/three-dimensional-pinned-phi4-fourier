import SlabHeat3D.FaceCorrelationGap
import SlabHeat3D.SourceHarmonicRead
import SlabHeat3D.Crossing233Scale
import SlabHeat3D.ReferenceSimplex
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
variable {n M : ℕ} [NeZero M] {ν ε : ℝ}
variable (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4) (hn : 0<n)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Q" => (fun x : Phase n M => (sigma (Prod.snd x):ℂ))

/-- Harmonic covariance response of the signed faces divided by M². -/
def harmonicCorr233 (V : Mat) (t : ℝ) :=
  ((n:ℂ)+1)*reversedQuadraticTrace (faceTimeHessian V t) faceInitial

def harmonicFlux233 (V : Mat) (T : ℝ) := (1/2:ℂ)-tentReading (harmonicCorr233 V) T

theorem harmonic_face233 (V : Mat) (t : ℝ) :
    harmonicCorr233 V t=(1/(2*(area M:ℂ)))*
      ∑ o : BathPort M,faceSign o*faceTimeHessian V t (portLeg n o) (portLeg n o) := by
  have h : ∀ F : J → J → ℂ,
      (∑ i,∑ j,((momentumSign i:ℂ)*(momentumSign j:ℂ)*F i j)*faceInitial i j)=
        ∑ o : BathPort M,faceSign o*F (portLeg n o) (portLeg n o) := by
    intro F
    simp only [faceInitial,mul_sum]
    simp_rw [sum_comm (s:=univ (α:=J)) (t:=univ (α:=BathPort M))]
    simp [portLeg,momentumSign,mul_comm]
  have hn' : (n:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have hm : (area M:ℂ)≠0 := by
    have := NeZero.pos M
    exact Complex.ofReal_ne_zero.mpr (by unfold area; positivity)
  rw [harmonicCorr233,reversedQuadraticTrace,h,Complex.real_smul,slabVolume]
  push_cast
  field_simp

theorem harmonic_eq233 {t : ℝ} (ht : 0≤t) :
    harmonicCorr233 W t=((n:ℂ)+1)*harmonicSourcePair ν ε W Q t := by
  have h := (harmonic_source_read (M:=M) (n:=n) p a s faceInitial ht).2
  simp_rw [face_initial_sigma] at h
  rw [harmonicCorr233,h]

include hn in
theorem gap_eq233 {t : ℝ} (ht : 0≤t) :
    faceCorrelationGap W ν ε t=(sourceCorrelation n M ν 1 ε t:ℂ)/(area M:ℂ)-
      harmonicCorr233 W t := by
  have e : Q=energyAppellTensor W (referenceGibbs W) (halfSlots faceInitial) := by
    rw [harmonic_two_tensor p zero_le_one a s]
    exact funext fun x => (face_initial_sigma W x).symm
  have q : Q ∈ phasePolys n M 2 := by rw [e]; exact wick_tensor_mem _ _ _
  rw [face_correlation_gap p a s ht,harmonic_eq233 p a s ht,mul_sub,
    prepared_source_reversal p a hn (phase_polys_growth q) ht,sourceCorrelation_transition p zero_le_one a hn,
    ←integral_complex_ofReal]
  have r : truePair ν 1 ε Q t=
      (∫ x, ((sigma x.2 * equilibriumTransition ν 1 ε t (fun y => sigma y.2) x:ℝ):ℂ)
        ∂gibbs n M ν 1 ε) := by
    simp only [truePair,trueSource,reversed_source_even,Complex.ofReal_mul,mul_comm]
  rw [r,slabVolume,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,
    div_mul_eq_div_div,←mul_div_assoc,mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]

end
end SlabHeat3D
