import SlabHeat3D.ForceEndpointMoments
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

theorem force_record_integrable {t : ℝ} (ht : 0≤t) (p q : J → ℝ) (j : I) :
    Integrable (fun z : Ω => (z.1.2 j^2-1)*recordWick W p q (E t z)) μ := by
  letI := gibbs_probability (n:=n) (M:=M) hν unitSpring he
  have g (f : Ph → ℝ) (h : TG f) := (physical_temperate_integrable hν unitSpring he h).1
  have a := force_endpoint_powers hν he hs g ht p
  have b := force_endpoint_powers hν he hs g ht q
  have m : AllPowers μ (fun z : Ω => z.1.2 j^2-1) := fun r hr =>
    (force_initial_powers g (((phase_momentum_temperate j).pow 2).sub
      (Function.HasTemperateGrowth.const 1)) r hr).comp_measurePreserving measurePreserving_fst
  have c : AllPowers μ (fun z : Ω => chartRead W p (E t z)^3-3*(p ⬝ᵥ p)*chartRead W p (E t z)) := by
    intro r hr
    simp only [pow_succ,pow_zero,one_mul]
    exact (((a.mul a).mul a) r hr).sub ((a r hr).const_mul _)
  exact (m.mul (c.mul b)).integrable

theorem force_endpoint_product {t : ℝ} (ht : 0≤t) (p q : J → ℝ) :
    Integrable (fun z => chartRead W p (E t z)*chartRead W q (E t z)) μ := by
  letI := gibbs_probability (n:=n) (M:=M) hν unitSpring he
  have g (f : Ph → ℝ) (h : TG f) := (physical_temperate_integrable hν unitSpring he h).1
  exact ((force_endpoint_powers hν he hs g ht p).mul
    (force_endpoint_powers hν he hs g ht q)).integrable

end
end SlabHeat3D
