import SlabHeat3D.FaceRecordClock
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff Matrix SchwartzMap
variable {n M k : ℕ} [NeZero M]
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "oneSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "ρ" => referenceGibbs W
local notation "C" => hartreeProfile n M hν oneSpring he hs

include hn

/-- R13 (112), face test, using precisely the integrability and
inversion inputs of R11 (88). F_partial retains the entire half-line. -/
theorem face_source_frequency (z : ℝ) {δ L : ℝ} (hd : 0<δ) (h : δ≤L)
    {b : ℝ → ℂ} (ib : Integrable b)
    (inv : ∀ a,0≤a → (∫ η,b η*portPhase η a)=faceRecordClock n z δ L a) :
    let Q := fun x : Ph => (sigma x.2:ℂ)
    let F := fun η => energyAppellTensor W ρ (halfSlots (faceHessian W (η/n)))
    let r := fun η => b η*sourceFrequencyReturn W C ν ε (L*n) (η/n) (F η)
    Integrable r ∧ (∫ t in Ioi 0,faceRecordClock n z δ L (t/n)*
      (preparedSourcePair ν ε Q t-harmonicSourcePair ν ε W Q t))=∫ η,r η := by
  intro Q F r
  have q : Q ∈ phasePolys n M 2 := by
    have e : Q=energyAppellTensor W ρ (halfSlots faceInitial) := by
      rw [harmonic_two_tensor hν oneSpring he hs]
      exact funext fun x => (face_initial_sigma W x).symm
    rw [e]
    exact wick_tensor_mem _ _ _
  rw [←one_mul (∫ η,r η)]
  refine physical_source_frequency hν he hs hn (hd.le.trans h) measurableSet_Ioi
    Ioc_subset_Ioi_self (Subset.refl _) ib (face_record_clock_cont n z δ L)
    (fun _ => face_record_clock_stop n z h) inv q
    (K:=fun s => halfSlots (faceTimeHessian W s))
    (half_input_integrable (face_time_integrable hν oneSpring he hs)) ?_
    (F:=F) one_ne_zero (fun _ => wick_tensor_mem _ _ _) ?_
  · intro s a
    rw [harmonic_two_tensor hν oneSpring he hs]
    exact funext (harmonic_sigma_transition hν oneSpring he hs a)
  · intro η
    rw [frequency_half_slots,integrated_face,one_smul]

end
end SlabHeat3D
