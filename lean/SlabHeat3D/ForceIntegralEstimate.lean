import SlabHeat3D.ForceCovarianceBound
import SlabHeat3D.ForceBulkFrequency
import SlabHeat3D.ForceFaceFrequency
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

/-- Uniform constant in (114). K bounds the input matrix and d
multiplies the appropriate small frequency factor. -/
def forceIntegralCost (ν K d : ℝ) :=
  3*forceReadCost ν K d (forceGapCost ν)*((1/ν^2+1)/2)

include hn in
theorem force_integral_estimate {A : Quad} (sym : ∀ a b,A a b=A b a)
    {K d m : ℝ} (hk : 0≤K) (ha : PairBound A K) (hd : 0≤d) (hm : 0≤m)
    (diag : ∀ i,‖forceDiagonal W (energyAppellTensor W ρ (halfSlots A)) i‖≤d*m)
    (T : ℝ) :
    (∫ t in Ioc 0 T,‖harmonicSourcePair ν ε W (hartreePerturbation C
      (energyAppellTensor W ρ (halfSlots A))) t‖)≤forceIntegralCost ν K d*(m+ε^2) := by
  have p := force_gap_cost_nonneg hν
  refine (force_time_integral hν he hs hn sym hk ha (mul_nonneg p (sq_nonneg ε))
    (force_covariance_bound hν he hs) (mul_nonneg hd hm) diag T).trans ?_
  have a : d*m≤d*(m+ε^2) := by gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
  have b : forceGapCost ν*ε^2≤forceGapCost ν*(m+ε^2) := by
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm) p
  refine le_trans (b:=3*forceReadCost ν K (d*(m+ε^2)) (forceGapCost ν*(m+ε^2))*((1/ν^2+1)/2)) ?_ ?_
  · unfold forceReadCost
    gcongr
  · unfold forceIntegralCost forceReadCost
    exact le_of_eq (by ring)

include hn in
/-- R13 (114), face test. -/
theorem force_face_integral (L η : ℝ) :
    let F := energyAppellTensor W ρ (halfSlots (faceHessian W (η/n)))
    (∫ t in Ioc 0 (L*n),‖harmonicSourcePair ν ε W (hartreePerturbation C F) t‖)≤
      forceIntegralCost ν (1/2) (1/2*(1/ν)+1/(2*ν^2))*(min 1 (|η|/n)+ε^2) :=
  force_integral_estimate hν he hs hn (face_hessian_symmetric _ _) (by norm_num)
    (face_hessian_bound hν unitSpring he hs _) (by positivity) (by positivity)
    (force_face_bound hν he hs η) _

include hn in
/-- R13 (114), general packet with the 1/n inside the input. -/
theorem force_packet_integral {L K : ℝ} (hl : 0≤L) (hk : 0≤K)
    {u : Fin (n+1) → ℂ} (hu : cMass u=1) {g : PacketPoint → ℂ} (cg : Continuous g)
    (bg : ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ‖g x‖≤K) (η : ℝ) :
    let F := energyAppellTensor W ρ (halfSlots (bulkHessian W (packetHessian u g) L (η/n)))
    (∫ t in Ioc 0 (L*n),‖harmonicSourcePair ν ε W (hartreePerturbation C F) t‖)≤
      forceIntegralCost ν (L*K) (L*K*(1/ν)+(2+L)*(K*(1/ν)*(1/ν)))*
        (min 1 ((1+|η|)/n)+ε^2) :=
  force_integral_estimate hν he hs hn (bulk_hessian_symmetric (packet_odd_symmetric _) _ _ _)
    (mul_nonneg hl hk) (bulk_hessian_bound hν unitSpring he hn hs hl hk (packet_hessian_bound hu cg hk bg) _)
    (by positivity) (by positivity) (force_packet_bound hν he hs hl hk hu cg bg hn η) _

end
end SlabHeat3D
