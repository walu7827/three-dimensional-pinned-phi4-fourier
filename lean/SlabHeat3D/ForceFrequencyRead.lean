import SlabHeat3D.PhysicalSourceFrequency
import SlabHeat3D.PacketSourceFrequency
import SlabHeat3D.FaceMiddleFrequency
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "G" => gibbs n M ν 1 ε
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "H" => harmonicTransition W
local notation "Root" => Matrix I I ℝ
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))
open ProbabilityTheory
local notation "Ω" => PreparedSample n M
local notation "μ" => Measure.prod G (bathLaw M)
local notation "D" => decodeEnergy W⁻¹
local notation "S" => oneCoefficientFlow W
local notation "E" => recordEndpoint W
local notation "V" => slabVolume n M
local notation "e" => (fun a : J => (Pi.single a 1 : J → ℝ))

/-- The first integral in braces in R13 (112), without its exterior ε. -/
def forceFrequency (U : Root) (c : Field n M) (ν ε T ξ : ℝ) (F : Ph → ℂ) :=
  ∫ t in 0..T,portPhase ξ t*harmonicSourcePair ν ε U (hartreePerturbation c F) t

include hn in
theorem force_frequency_integrable {T : ℝ} (ht : 0≤T) {s : Set ℝ}
    (ms : MeasurableSet s) (pos : s ⊆ Ioi 0) {b : ℝ → ℂ} (ib : Integrable b)
    {Q : Ph → ℂ} {K : ℝ → ComplexSlots J 2}
    (ik : ∀ a,IntegrableOn (fun t => K t a) s)
    (eq : ∀ t,0≤t → H t Q=energyAppellTensor W ρ (K t))
    {F : ℝ → Ph → ℂ} {z : ℂ} (hz : z≠0) (hf : ∀ η,F η ∈ phasePolys n M 2)
    (norm : ∀ η,energyAppellTensor W ρ (frequencyInput n M s K η)=z • F η) :
    Integrable (fun η => b η*forceFrequency W C ν ε T (η/n) (F η)) := by
  have a : ∀ᵐ u ∂volume.restrict (Ioc 0 T),0≤u :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.1.le
  have i := (quadratic_box_read hν he hs ms pos ib
    (w:=fun t => ∫ η,b η*portPhase (η/n) t) (fun _ _ => rfl)
    (d:=id) measurable_id a ik eq hf norm (R:=firstSourceClock W C ν ε)
    (first_clock_reads hν he hs hn)
    (fun _ h => (first_clock_cont hν he hs hn h).integrableOn_Ioc)).1
  apply ((i.div_const z).div_const (V:ℂ)).congr
  filter_upwards with η
  rw [forceFrequency,←first_frequency_bracket hν he hs ht]
  simp only [id_eq]
  field_simp

include hn in
theorem force_face_frequency_integrable {T : ℝ} (ht : 0≤T) {b : ℝ → ℂ} (ib : Integrable b) :
    Integrable (fun η => b η*forceFrequency W C ν ε T (η/n)
      (energyAppellTensor W ρ (halfSlots (faceHessian W (η/n))))) := by
  refine force_frequency_integrable hν he hs hn ht measurableSet_Ioi (Subset.refl _) ib
    (Q:=fun x => (sigma x.2:ℂ)) (K:=fun t => halfSlots (faceTimeHessian W t))
    (half_input_integrable (face_time_integrable hν unitSpring he hs)) ?_ one_ne_zero
    (fun _ => wick_tensor_mem _ _ _) ?_
  · intro t h
    rw [harmonic_two_tensor hν unitSpring he hs]
    exact funext (harmonic_sigma_transition hν unitSpring he hs h)
  · intro η
    rw [frequency_half_slots,integrated_face,one_smul]

include hn in
theorem force_packet_frequency_integrable {L : ℝ} (hl : 0≤L) {b : ℝ → ℂ} (ib : Integrable b)
    (A : Quad) :
    Integrable (fun η => b η*forceFrequency W C ν ε (L*n) (η/n)
      (energyAppellTensor W ρ (halfSlots (bulkHessian W A L (η/n))))) := by
  refine force_frequency_integrable hν he hs hn (by positivity) measurableSet_Ioc Ioc_subset_Ioi_self ib
    (Q:=energyAppellTensor W ρ (halfSlots A)) (K:=fun t => halfSlots (transportedHessian W A t))
    (half_input_integrable (fun i j => (transport_cont W A i j).integrableOn_Ioc)) ?_
    (by exact_mod_cast hn.ne' : (n:ℂ)≠0) (fun _ => wick_tensor_mem _ _ _)
    (fun η => packet_clock_scale hν he hs A L η hn)
  intro t h
  rw [harmonic_wick_transition hν unitSpring he hs h,transport_half_slots]

end
end SlabHeat3D
