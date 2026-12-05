import SlabHeat3D.ForceBulkParts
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

/-- R13 before (114), with both the uniform and small-frequency
estimates on the physical derivative of the original packet input. -/
theorem force_packet_bound {L K : ℝ} (hl : 0≤L) (hk : 0≤K)
    {u : Fin (n+1) → ℂ} (hu : cMass u=1) {g : PacketPoint → ℂ} (cg : Continuous g)
    (bg : ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ‖g x‖≤K)
    (hn : 0<n) (η : ℝ) (i : I) :
    ‖forceDiagonal W (energyAppellTensor W ρ
      (halfSlots (bulkHessian W (packetHessian u g) L (η/n)))) i‖≤
      (L*K*(1/ν)+(2+L)*(K*(1/ν)*(1/ν)))*min 1 ((1+|η|)/n) := by
  let A : Quad := packetHessian u g
  have sym : ∀ a b,A a b=A b a := packet_odd_symmetric _
  have op : PairBound A K := packet_hessian_bound hu cg hk bg
  rw [force_diagonal_read hν he hs (bulk_hessian_symmetric sym _ _ _)]
  refine force_min_bound (by positivity) (by positivity) (by positivity)
    (force_site_bounds hν he hs (by positivity)
      (bulk_hessian_bound hν unitSpring he hn hs hl hk op _) i).1 ?_
  have e := congrArg norm (force_bulk_parts hν he hs sym hl (η/n) i)
  dsimp only at e
  rw [norm_mul,Complex.norm_ofNat] at e
  have b := force_bulk_endpoint_cost hl (by positivity : 0≤K*(1/ν)*(1/ν))
    (force_pair_continuous W A (qrow i) (qrow i))
    (fun _ ht => (force_site_bounds hν he hs hk
      (transport_pair_bound hν unitSpring he hs hk op ht) i).2) η hn
  refine le_trans ?_ (e.le.trans b)
  linarith [norm_nonneg (forcePair (bulkHessian W A L (η/n)) (prow i) (qrow i))]

end
end SlabHeat3D
