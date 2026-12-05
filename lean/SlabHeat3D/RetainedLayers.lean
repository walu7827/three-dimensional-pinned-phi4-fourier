import SlabHeat3D.IncomingFrequency
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter Asymptotics
variable {n M k : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n) (hs : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

variable (ξ T : ℝ) (R : ℕ → ℝ) (w : ℝ → ℂ) (K : ComplexSlots (SlabCoord (Site n M)) 2)
local notation "I₀" => incomingRead hν hg he ξ hs R w K T
local notation "M₀" => averageRead hν hg he ξ hs R w K T
local notation "Z₀" => terminalRead hν hg he ξ hs R w K T
local notation "E₀" => remainderRead hν hg he ξ hs R w K T
local notation "F" => appellStart hν hg he ξ hs R w K T
local notation "Z" => terminalSum hν hg he ξ hs R w K T
variable {c C D : ℝ}

/-- Paper layer i+2. The actual diagonal, return and second-order
contributions are kept together in the signed generator remainder. -/
def signedLayer (i : ℕ) := (ε:ℂ)^i*(M₀ (i+1)+E₀ (i+1))

/-- Retain the initial Appell correction even when no later layer
is kept. Keeping p summands means retaining through layer L=p+1. -/
def retainedRead (p : ℕ) :=
  F-I₀ 1+∑ i ∈ range p,signedLayer hν hg he hs ξ T R w K i

local notation "Y" => signedLayer hν hg he hs ξ T R w K
local notation "P" => retainedRead hν hg he hs ξ T R w K

include hn in
theorem retained_read_identity (ht : 0≤T) (control : LayerControl U D c)
    (a : SourceSchedule R w D (k+1)) (d : SourceDegreeBudget ν g ε C (k+1))
    {p : ℕ} (le : p≤k) :
    F-P p+Z (p+1)=(ε:ℂ)^p*I₀ (p+1) := by
  have eq := signed_iteration ε I₀ M₀ Z₀ E₀ p (fun j hj h =>
    (source_step_costs hν hg he hn ξ hs R w K ht control a d hj (by omega)).1)
  change I₀ 1+Z (p+1)=(∑ i ∈ range p,Y i)+(ε:ℂ)^p*I₀ (p+1) at eq
  rw [retainedRead]
  linear_combination eq

include hn in
theorem omitted_identity (ht : 0≤T) (control : LayerControl U D c)
    (a : SourceSchedule R w D (k+1)) (d : SourceDegreeBudget ν g ε C (k+1))
    {p : ℕ} (le : p≤k) :
    F-P p+Z (k+1)=(∑ i ∈ range k \ range p,Y i)+(ε:ℂ)^k*I₀ (k+1) := by
  have e := retained_read_identity hν hg he hn hs ξ T R w K ht control a d (le_refl k)
  rw [sum_sdiff_eq_sub (range_mono le),←e,retainedRead,retainedRead]
  abel

include hn in
theorem omitted_integrable (ht : 0≤T) (control : LayerControl U D c)
    (a : SourceSchedule R w D (k+1)) (d : SourceDegreeBudget ν g ε C (k+1))
    {p : ℕ} (le : p≤k) {b : ℝ → ℂ} {x : ℝ → ComplexSlots J 2}
    (h : ∀ i,LatePhaseZero b n T (fun η => x η i)) :
    Integrable (fun η => b η*(appellStart hν hg he (η/n) hs R w (x η) T-
      retainedRead hν hg he hs (η/n) T R w (x η) p)) := by
  have i := incoming_read_integrable hν hg he hn hs ht R a.mem h (p+1)
  have j := (terminal_sum_cancellation hν hg he hn hs R a.mem h (p+1)).1
  refine ((i.const_mul ((ε:ℂ)^p)).sub j).congr (ae_of_all _ fun η => ?_)
  have e := retained_read_identity hν hg he hn hs (η/n) T R w (x η) ht control a d le
  simp only [Pi.sub_apply,eq_sub_of_add_eq e,mul_sub]
  ring

end
end SlabHeat3D
