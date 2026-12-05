import SlabHeat3D.FourthAttach
import SlabHeat3D.FourthRows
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
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "H" => harmonicTransition W
local notation "Root" => Matrix I I ℝ
open ProbabilityTheory
local notation "S" => oneCoefficientFlow W

def fourthSingle (q : J → ℝ) : ComplexSlots J 1 :=
  attachLeg q (fun _ : Fin 0 → J => 1)

theorem fourth_single_read (q : J → ℝ) :
    energyAppellTensor W ρ (fourthSingle q)=fun x => (chartRead W q x:ℂ) := by
  have z : energyAppellTensor W ρ (fun _ : Fin 0 → J => 1)=fun _ => 1 := by
    funext x
    simp [energyAppellTensor,harmonic_empty_appell hν unitSpring he hs]
  funext x
  rw [fourthSingle,fourth_attach_read hν he hs,z]
  simp

theorem fourth_pair_read (p q : J → ℝ) :
    energyAppellTensor W ρ (attachLeg p (fourthSingle q))=fun x => (fourthPair W p q x:ℂ) := by
  funext x
  rw [fourth_attach_read hν he hs,fourth_single_read hν he hs,
    fourth_complex_step (fourth_linear_step hν he hs q p),dotProduct_comm q p]
  simp [fourthPair]

theorem fourth_triple_read (p q : J → ℝ) :
    energyAppellTensor W ρ (attachLeg p (attachLeg p (fourthSingle q)))=
      fun x => (fourthTriple W p q x:ℂ) := by
  funext x
  rw [fourth_attach_read hν he hs,fourth_pair_read hν he hs,
    fourth_complex_step (fourth_pair_step hν he hs p q p),dotProduct_comm q p]
  unfold fourthPair fourthTriple
  push_cast
  ring

/-- The actual remainder from return_force_split is a pure fourth Wick row. -/
theorem fourth_tensor_read (p q : J → ℝ) :
    energyAppellTensor W ρ (attachThree p (fourthSingle q))=
      fun x => (returnFourth W p q x:ℂ) := by
  funext x
  rw [attachThree,fourth_attach_read hν he hs,fourth_triple_read hν he hs,
    fourth_complex_step (fourth_triple_step hν he hs p q p),dotProduct_comm q p]
  unfold fourthPair fourthTriple returnFourth recordWick wickLeft
  push_cast
  ring

theorem fourth_propagate_single (U : Root) (q : J → ℝ) (t : ℝ) :
    propagateSlots U t (fourthSingle q)=fourthSingle (oneCoefficientFlow U t q) := by
  rw [fourthSingle,propagate_attach,fourthSingle]
  congr 1
  funext a
  simp [propagateSlots,tensorEntry]

theorem fourth_transition {t : ℝ} (ht : 0≤t) (p q : J → ℝ) :
    H t (fun x => (returnFourth W p q x:ℂ))=
      fun x => (returnFourth W (S t p) (S t q) x:ℂ) := by
  rw [←fourth_tensor_read hν he hs,harmonic_wick_transition hν unitSpring he hs ht,
    propagate_three,fourth_propagate_single,fourth_tensor_read hν he hs]

end
end SlabHeat3D
