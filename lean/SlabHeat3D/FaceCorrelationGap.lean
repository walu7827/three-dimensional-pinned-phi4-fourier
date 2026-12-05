import SlabHeat3D.FaceLawRead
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
local notation "I" => Site n M
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "H" => harmonicTransition W
local notation "Q" => (fun x : Ph => (sigma (Prod.snd x):ℂ))
local notation "N" => ((n:ℂ)+1)

/-- C(t)-C_H(t) in R1, with the original two equilibrium laws and
area M². The separate factor N comes only from the volume convention. -/
def faceCorrelationGap (A : Matrix I I ℝ) (ν ε t : ℝ) :=
  ((sourceCorrelation n M ν 1 ε t:ℂ)-
    ∫ x,(sigma x.2:ℂ)*harmonicTransition A t Q x ∂referenceGibbs A)/(area M:ℂ)

theorem face_correlation_gap {t : ℝ} (ht : 0≤t) :
    faceCorrelationGap W ν ε t=N*
      (preparedSourcePair ν ε Q t-harmonicSourcePair ν ε W Q t) := by
  have a : preparedSourcePair ν ε Q t=(sourceCorrelation n M ν 1 ε t:ℂ)/(slabVolume n M:ℂ) := by
    rw [preparedSourcePair,sourceCorrelation,←integral_complex_ofReal]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    simp [equilibriumSourceAt,microPath,preparedState_zero hν unitSpring he]
  have b : harmonicSourcePair ν ε W Q t=
      (∫ x,(sigma x.2:ℂ)*H t Q x ∂ρ)/(slabVolume n M:ℂ) := by
    rw [harmonicSourcePair,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,
      one_div,div_eq_mul_inv,mul_comm]
    congr 1
    simp_rw [reversed_source_even,harmonic_sigma_transition hν unitSpring he hs ht,
      mul_comm (wickTwo _ _)]
    exact (face_law_read hν he hs _).symm
  rw [a,b,faceCorrelationGap,←sub_div,slabVolume]
  push_cast
  have p : (n:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [div_mul_eq_div_div,←mul_div_assoc,mul_div_cancel₀ _ p]

include hn in
theorem face_gap_continuous : ContinuousOn (faceCorrelationGap W ν ε) (Ici 0) := by
  have e : Q=energyAppellTensor W ρ (halfSlots faceInitial) := by
    rw [harmonic_two_tensor hν unitSpring he hs]
    exact funext fun x => (face_initial_sigma W x).symm
  have q : Q ∈ phasePolys n M 2 := by rw [e]; exact wick_tensor_mem _ _ _
  let P := truePair (n:=n) (M:=M) ν 1 ε
  have c : ContinuousOn (fun t => P (H t Q) 0) (Ici 0) :=
    harmonic_read_continuous hν he hs (u:=id) continuousOn_id (fun _ h => h)
      (R:=fun _ f => P f 0) (fun _ _ => true_reads hν he hn 0)
      (fun _ _ => continuousOn_const) q
  have v : ContinuousOn (fun t => N*(P Q t/(slabVolume n M:ℂ)-P (H t Q) 0/(slabVolume n M:ℂ))) (Ici 0) :=
    continuousOn_const.mul (((true_read_continuous hν he hn q).continuousOn.div_const _).sub (c.div_const _))
  refine v.congr fun t h => ?_
  rw [face_correlation_gap hν he hs (show 0≤t from h),
    prepared_source_reversal hν he hn (phase_polys_growth q) h,harmonic_source_zero_time hν he hs]

end
end SlabHeat3D
