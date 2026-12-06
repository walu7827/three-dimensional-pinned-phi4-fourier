import SlabHeat3D.ReturnGrades
import SlabHeat3D.ReturnEvenForce
import SlabHeat3D.OscillatorySource
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix (Site n M) (Site n M) ℝ
local notation "Quad" => J → J → ℂ
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "C₀" => hartreeProfile n M p zero_le_one he s
local notation "ρ" => referenceGibbs W
open Matrix

open scoped ComplexConjugate

def returnSixSlots (U : Root) (A : Quad) (T ξ : ℝ) : ComplexSlots J 6 :=
  ∫ t in Icc 0 T,portPhase ξ t • symSlots (labelledSixth U A t)

/-- R13 (110). Its identification with the sum of the two projected
terms, including the original sixth tensor, is in return_split. -/
def highReturn (U : Root) (c : Field n M) (A : Quad) (T ξ : ℝ) :=
  duhamelForce U c T ξ (fourthWick U A)-fourthWick U (fullReturnHessian U A T ξ)

def ReturnProjection (U : Root) (c : Field n M) (A : Quad) (T ξ : ℝ) : Prop :=
  let D := duhamelForce U c T ξ (fourthWick U A)
  let L := returnSixSlots U A T ξ
  let E := energyAppellTensor U (referenceGibbs U) (k:=4)
  (Integrable D (referenceGibbs U) ∧ (∫ x,D x ∂referenceGibbs U)=0) ∧
  IsHarmonicTwo U D (fourthWick U (fullReturnHessian U A T ξ)) ∧
  IsTopWickProjection U D L ∧
  ∃ K : ComplexSlots J 4,
    highReturn U c A T ξ=E K+energyAppellTensor U (referenceGibbs U) L ∧
    ∀ V : ComplexSlots J 4,D-E K ∈ orthogonalTests (referenceGibbs U) (E V)

theorem return_split {A : Quad} (sym : ∀ i j,A i j=A j i)
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j) (T ξ : ℝ) :
    ReturnProjection W C₀ A T ξ := by
  have z := return_constant_zero p he s sym odd T ξ
  have q := fourth_full_projection p he s sym T ξ
  have h : IsTopWickProjection W (duhamelForce W C₀ T ξ (fourthWick W A))
      (returnSixSlots W A T ξ) := by
    have eq : weightedSecondCollision W C₀ T (portPhase ξ) (fourthWick W A)=
        duhamelForce W C₀ T ξ (fourthWick W A) := by
      funext x
      exact integral_Icc_eq_integral_Ioc
    rw [←eq]
    exact harmonic_D_sixth p zero_le_one he s T ξ sym
  have a := (duhamel_force_average p he s T ξ (wick_tensor_mem W ρ (halfSlots A))).1
  exact ⟨z,q,h,return_grades p he s (K:=halfSlots (fullReturnHessian W A T ξ))
    (L:=returnSixSlots W A T ξ) a z (return_even_force p he s sym T ξ) q h⟩

theorem high_return_read (hn : 0<n) {T : ℝ} (ht : 0≤T) (A : Quad) (ξ : ℝ) :
    sourceRead ν 1 e T ξ (highReturn W C₀ A T ξ)=
      sourceRead ν 1 e T ξ (duhamelForce W C₀ T ξ (fourthWick W A))-
      sourceRead ν 1 e T ξ (fourthWick W (fullReturnHessian W A T ξ)) :=
  source_read_sub p zero_le_one he hn ξ ht
    (temperate_complex_mem p zero_le_one he (phase_polys_growth
      (duhamel_force_average p he s T ξ (wick_tensor_mem W ρ (halfSlots A))).1))
    (temperate_complex_mem p zero_le_one he (energy_tensor_growth _ _ _))

end
end SlabHeat3D
