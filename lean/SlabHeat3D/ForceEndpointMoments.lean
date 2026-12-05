import SlabHeat3D.ForceMomentumParts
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

theorem force_initial_powers {m : Measure Ph} [IsProbabilityMeasure m]
    (mom : ∀ f : Ph → ℝ,TG f → Integrable f m) {f : Ph → ℝ} (h : TG f) :
    AllPowers m f := by
  intro r hr
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt hr
  have p : (k:ℝ≥0∞)≠0 := (lt_of_le_of_lt bot_le hk).ne'
  apply MemLp.mono_exponent _ hk.le
  rw [←integrable_norm_rpow_iff (mom f h).aestronglyMeasurable p (by simp)]
  simpa only [ENNReal.toReal_natCast,Real.rpow_natCast,Pi.pow_apply,norm_pow] using (mom _ (h.pow k)).norm

def forceNoise (A : Root) (t : ℝ) (p : J → ℝ) (w : BathSample M) :=
  ∑ a,p a*noiseEnergyLeg A t a w

theorem force_noise_moments (A : Root) {t : ℝ} (ht : 0≤t) (p : J → ℝ) :
    AllPowers (bathLaw M) (forceNoise A t p) ∧ (∫ w,forceNoise A t p w ∂bathLaw M)=0 := by
  have h := noise_energy_block A ht (id : J → J)
  exact ⟨fun _ hp => (h.gaussian p).memLp hp,h.linear_zero p⟩

theorem force_endpoint_split (p : J → ℝ) (t : ℝ) (z : Ω) :
    chartRead W p (E t z)=chartRead W (S t p) z.1+forceNoise W t p z.2 := by
  rw [chart_read_value,recordEndpoint,chart_decode_energy _ _
    (physical_energy_root_inverse hν unitSpring he hs).2.1,chart_read_value]
  simp only [dotProduct,freeEnergyLeg,mul_add,sum_add_distrib,forceNoise]
  congr 1
  simp only [←coefficient_entry_apply W t p,sum_mul,mul_sum,coefficientEntry]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem force_endpoint_powers {m : Measure Ph} [IsProbabilityMeasure m]
    (mom : ∀ f : Ph → ℝ,TG f → Integrable f m) {t : ℝ} (ht : 0≤t) (p : J → ℝ) :
    AllPowers (m.prod (bathLaw M)) (fun z => chartRead W p (E t z)) := by
  simp_rw [force_endpoint_split hν he hs]
  intro r hr
  exact ((force_initial_powers mom (chartRead W (S t p)).hasTemperateGrowth r hr).comp_measurePreserving
    measurePreserving_fst).add
    (((force_noise_moments W ht p).1 r hr).comp_measurePreserving measurePreserving_snd)

end
end SlabHeat3D
