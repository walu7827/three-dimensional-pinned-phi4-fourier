import SlabHeat3D.ForceFaceFrequency
import SlabHeat3D.ForceBulkFrequency
import SlabHeat3D.ForcePortMass
import SlabHeat3D.StationaryWickPair
import SlabHeat3D.SourceHarmonicRead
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

include hν he in
theorem force_momentum_twice (j : I) {f g k : Ph → ℝ}
    (a : WickStep (momentumDirection j) f g) (b : WickStep (momentumDirection j) g k) :
    (∫ x,(x.2 j^2-1)*f x ∂G)=∫ x,k x ∂G := by
  have p : WickStep (momentumDirection j) (fun x => x.2 j) (fun _ => 1) :=
    (WickStep.linear _ (energyLeg (1:Root) (.inr j))).replace
      (fun _ => by rw [energy_leg_momentum,if_pos rfl])
  have u := momentum_grade_parts hν unitSpring he j p.growth a.growth
  have v := momentum_grade_parts hν unitSpring he j (Function.HasTemperateGrowth.const 1) b.growth
  simp only [momentumD,a.value,p.value,←sq] at u
  simp only [momentumD,b.value,(WickStep.constant (momentumDirection j) 1).value,
    one_mul,sub_zero] at v
  rw [←u,←v]

theorem force_endpoint_step (p : J → ℝ) (j : I) (t : ℝ) (w : BathSample M) :
    WickStep (momentumDirection j) (fun x => chartRead W p (E t (x,w)))
      (fun _ => S t p (.inr j)) := by
  obtain ⟨c,h⟩ := record_affine hν he hs p t w
  simp_rw [h]
  apply (WickStep.affine _ _ _).replace
  intro x
  simp [chartRead,ContinuousLinearMap.sum_apply,energy_leg_momentum,mul_ite]

/-- R13 (114). Hold the bath path fixed during the two integrations
in the initial momentum. The second derivative is still random. -/
theorem force_noise_slice (p q : J → ℝ) (j : I) (t : ℝ) (w : BathSample M) :
    (∫ x : Ph,(x.2 j^2-1)*recordWick W p q (E t (x,w)) ∂G)=
      ∫ x : Ph,wickSecond (p ⬝ᵥ p) (S t p (.inr j)) (S t q (.inr j))
        (chartRead W p (E t (x,w))) (chartRead W q (E t (x,w))) ∂G := by
  obtain ⟨a,b,_⟩ := wick_left_steps (p ⬝ᵥ p) (force_endpoint_step hν he hs p j t w)
    (force_endpoint_step hν he hs q j t w)
  exact force_momentum_twice hν he j a b

end
end SlabHeat3D
