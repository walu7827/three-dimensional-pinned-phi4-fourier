import SlabHeat3D.SourceStepCosts
import SlabHeat3D.SignedIteration
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
variable {n M k : ℕ} [NeZero M]
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

variable (hn : 0<n) {T : ℝ} (ξ : ℝ)

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

variable (R : ℕ → ℝ) (w : ℝ → ℂ) (K : ComplexSlots (SlabCoord (Site n M)) 2)

local notation "I₀" => incomingRead hν hg he ξ hs R w K T
local notation "M₀" => averageRead hν hg he ξ hs R w K T
local notation "Z₀" => terminalRead hν hg he ξ hs R w K T
local notation "E₀" => remainderRead hν hg he ξ hs R w K T
local notation "A₀" => markIntegral (R 0) w
local notation "D₀" => timeSize (R 0) w
local notation "H₀" => Real.sqrt (T/((n:ℝ)+1))
variable {c C D : ℝ}

/-- Exact costs before absorbing fixed parameters and factorials
into the per-layer constants of R21 (184). -/
def iterationCost (c C ε : ℝ) (R : ℕ → ℝ) (a d z : ℝ) (k : ℕ) :=
  initialCost c C ε d z+
    (∑ i ∈ range (k-1),ε^i*(meanCost c R d z (i+1)+remainderCost c C ε R a d z (i+1)))+
    ε^(k-1)*lastCost c R d z k

def terminalSum (T : ℝ) (k : ℕ) :=
  ∑ i ∈ range (k-1),(ε:ℂ)^i*terminalRead hν hg he ξ hs R w K T (i+1)

include hn in
/-- The signed estimate used immediately before frequency integration
in (184). No absolute value has been taken on a terminal value. -/
theorem before_frequency_integration (ht : 0≤T) (control : LayerControl U D c)
    (a : SourceSchedule R w D k) (b : SourceDegreeBudget ν g ε C k) :
    ‖appellStart hν hg he ξ hs R w K T+terminalSum hν hg he ξ hs R w K T k‖≤
      H₀*iterationCost c C ε R A₀ D₀ (layerSize K) k := by
  have pos := a.positive
  refine signed_iteration_bound he I₀ M₀ Z₀ E₀ _ (k-1) _ _
    (meanCost c R D₀ (layerSize K)) (remainderCost c C ε R A₀ D₀ (layerSize K))
    (first_read_cost hν hg he hn ξ hs R w K ht control a b) ?_ ?_
  · rw [Nat.sub_add_cancel pos]
    exact last_read_cost hν hg he hn ξ hs R w K ht control a b
  · intro j hj le
    exact source_step_costs hν hg he hn ξ hs R w K ht control a b hj (by omega)

end
end SlabHeat3D
