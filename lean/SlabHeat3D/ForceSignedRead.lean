import SlabHeat3D.ForceTwoLegRead
import SlabHeat3D.ForceSample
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

/-- One column of the real physical momentum derivative. The two
summands correspond to removing qq and qY, respectively. -/
def forceColumn (U : Root) (ν ε t : ℝ) (p q : J → ℝ) (j : I) :=
  let a := oneCoefficientFlow U t p
  let b := oneCoefficientFlow U t q
  a (.inr j)^2*(p ⬝ᵥ q+forceGap U ν ε a b)+a (.inr j)*b (.inr j)*forceGap U ν ε a a

theorem force_signed_read {t : ℝ} (ht : 0≤t) (p q : J → ℝ) :
    let f := forceSample W t (fun x => (recordWick W p q x:ℂ))
    Integrable f μ ∧ (∫ z,f z ∂μ)=
      3*∑ o : BathPort M,faceSign o*(forceColumn W ν ε t p q (heatSite o):ℂ) := by
  intro f
  let R := fun (o : BathPort M) (z : Ω) => (z.1.2 (heatSite o)^2-1)*recordWick W p q (E t z)
  let F := fun (o : BathPort M) (z : Ω) => faceSign o*(R o z:ℂ)
  have i (o) : Integrable (F o) μ :=
    (force_record_integrable hν he hs ht p q (heatSite o)).ofReal.const_mul _
  have a : f=fun z => (1/2:ℂ)*∑ o,F o z := by
    funext z
    unfold f forceSample
    rw [force_signed_source,mul_left_comm]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun o _ => by unfold F R; push_cast; ring
  rw [a]
  refine ⟨(integrable_finset_sum _ fun o _ => i o).const_mul _,?_⟩
  rw [integral_const_mul,integral_finset_sum _ (fun o _ => i o),mul_sum,mul_sum]
  refine sum_congr rfl fun o _ => ?_
  have h : (∫ z,R o z ∂μ)=6*forceColumn W ν ε t p q (heatSite o) := by
    unfold R
    rw [force_two_leg_read hν he hs ht]
    unfold forceColumn
    ring
  unfold F
  rw [integral_const_mul,integral_complex_ofReal,h]
  push_cast
  ring

end
end SlabHeat3D
