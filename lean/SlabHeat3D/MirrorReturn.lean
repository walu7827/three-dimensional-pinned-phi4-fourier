import SlabHeat3D.MirrorReference
import SlabHeat3D.MirrorPerturbation
import SlabHeat3D.MirrorFourthInput
import SlabHeat3D.MirrorQuadraticInput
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
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "C₀" => hartreeProfile n M p zero_le_one he s
local notation "ρ" => referenceGibbs W
open Matrix

/-- R13 (110), including both pieces of the first force. -/
theorem mirror_return {A : Quad} (sym : ∀ i j,A i j=A j i)
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j) (T ξ : ℝ) (x : Ph) :
    duhamelForce W C₀ T ξ (fourthWick W A) (slabReflection x)=
      -duhamelForce W C₀ T ξ (fourthWick W A) x := by
  let Q := fourthWick W (returnInputMatrix W (forceDiagonal W (fourthWick W A)))
  have split : hartreePerturbation C₀ (fourthWick W A)=fourthInput W A+Q :=
    sub_eq_iff_eq_add.mp (return_force_split p he s sym)
  have q : Q ∈ phasePolys n M 4 :=
    phase_polys_mono (show 2≤4 by decide) (wick_tensor_mem _ _ _)
  unfold duhamelForce
  rw [←integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have h := ht.1.le
  have d := (phase_polys_growth (harmonic_transition_lower p zero_le_one he s h
    (hartree_perturbation_degree C₀ (wick_tensor_mem W ρ (halfSlots A)))).2).1.differentiable
    (by simp)
  have a (y : Ph) : ReadsPolys 4 (fun f => harmonicTransition W t f y) := by
    have r : ReadsPolys 4 (fun g : Ph → ℂ => g y) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    exact r.harmonic p he s h
  rw [←mul_neg]
  congr 1
  apply mirror_perturbation p he s d _ x
  intro y
  change harmonicTransition W t (hartreePerturbation C₀ (fourthWick W A)) (slabReflection y)=
    -harmonicTransition W t (hartreePerturbation C₀ (fourthWick W A)) y
  rw [split,(a _).add (fourth_input_poly p he s A) q,(a _).add (fourth_input_poly p he s A) q,
    mirror_fourth_input p he s odd h,show harmonicTransition W t Q (slabReflection y)=
      -harmonicTransition W t Q y from mirror_quadratic_input p he s sym odd h y]
  ring

/-- R13 §4, last bullet. The harmonic expectation exists and vanishes
at every frequency on each board, before taking the true-source pairing. -/
theorem return_constant_zero {A : Quad} (sym : ∀ i j,A i j=A j i)
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j) (T ξ : ℝ) :
    let D := duhamelForce W C₀ T ξ (fourthWick W A)
    Integrable D ρ ∧ (∫ x,D x ∂ρ)=0 := by
  intro D
  have i : Integrable D ρ := fourth_complex_integrable p he s (phase_polys_growth
    (duhamel_force_average p he s T ξ (wick_tensor_mem W ρ (halfSlots A))).1)
  refine ⟨i,?_⟩
  have m := mirror_reference (n:=n) (M:=M) p he s
  have h := integral_map m.measurable.aemeasurable (f:=D)
    (by rw [m.map_eq]; exact i.aestronglyMeasurable)
  rw [m.map_eq,show (fun x => D (slabReflection x))=(fun x => -D x) from
    funext (mirror_return p he s sym odd T ξ),integral_neg] at h
  linear_combination (norm := ring) h / 2

end
end SlabHeat3D
