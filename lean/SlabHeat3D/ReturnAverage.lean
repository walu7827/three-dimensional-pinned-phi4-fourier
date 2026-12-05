import SlabHeat3D.ReturnMeasurable
import SlabHeat3D.ReturnEnvelopeLimit
import SlabHeat3D.ForceDensityLimits
import SlabHeat3D.ForceRemoval
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "Root" => Matrix I I ℝ
open ProbabilityTheory

/-- The contribution to the left side of (115) from the quadratic
input alone. return_separation identifies the remaining input exactly. -/
def returnContribution (U : Root) (ν ε L : ℝ) (A : ℝ → Quad) (b : ℝ → ℂ) (η : ℝ) :=
  b η*returnRead U ν ε (L*n) (η/n)
    (forceDiagonal U (energyAppellTensor U (referenceGibbs U) (halfSlots (A η))))

include hn in
theorem return_average {L K r : ℝ} (hl : 0≤L) (hk : 0≤K)
    {A : ℝ → Quad} (sym : ∀ η a b,A η a b=A η b a)
    (ma : ∀ a b,Measurable (fun η => A η a b))
    (hd : ∀ η i,‖forceDiagonal W (energyAppellTensor W ρ (halfSlots (A η))) i‖≤
      K*min 1 ((1+|η|)/n))
    {b : ℝ → ℂ} (ib : Integrable b)
    {w : ℝ → ℝ} (bw : ∀ η,‖b η‖*(1+|η|)≤w η)
    (iw : Integrable (returnWeight (returnAverageCost ν L K) w n))
    (small : (∫ η,returnWeight (returnAverageCost ν L K) w n η)<r) :
    Integrable (returnContribution W ν ε L A b) ∧
      (∫ η,‖returnContribution W ν ε L A b η‖)<r := by
  have m := return_read_measurable hν he hs (return_input_measurable hν he hs sym ma) (L*n)
  have p (η) := return_weight_bound hν he hs hn hl hk η (hd η) (bw η)
  have i : Integrable (returnContribution W ν ε L A b) :=
    iw.mono' (ib.aestronglyMeasurable.mul m.aestronglyMeasurable) (ae_of_all _ p)
  exact ⟨i,lt_of_le_of_lt (integral_mono i.norm iw p) small⟩

theorem return_average_tail {ν L K : ℝ} (hν : 0<ν) (hl : 0≤L) (hk : 0≤K)
    {w : ℝ → ℝ} (iw : Integrable w) (pw : ∀ η,0≤w η) {r : ℝ} (hr : 0<r) :
    ∀ᶠ n in atTop,Integrable (returnWeight (returnAverageCost ν L K) w n) ∧
      (∫ η,returnWeight (returnAverageCost ν L K) w n η)<r := by
  obtain ⟨i,p⟩ := return_weight_limit iw pw
    (show 0≤returnAverageCost ν L K by unfold returnAverageCost returnTimeCost; positivity)
  exact (p.eventually_lt_const hr).mono fun n a => ⟨i n,a⟩

end
end SlabHeat3D
