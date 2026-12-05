import SlabHeat3D.FourthMomentum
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
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "H" => harmonicTransition W
local notation "Root" => Matrix I I ℝ
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
open ProbabilityTheory
local notation "S" => oneCoefficientFlow W
local notation "E" => recordEndpoint W
local notation "e" => (fun a : J => (Pi.single a 1 : J → ℝ))

def fourthInput (U : Root) (A : Quad) : Ph → ℂ :=
  ∑ i : I,∑ b : J,(-A (.inr i) b) •
    (fun x => (returnFourth U (energyTestRow U (siteTestRow i)) (e b) x:ℂ))

/-- The entire Hessian after the two cross contractions. The sum in b
is linear in the one distinguished propagated row Y_F E(t). -/
def fourthOutput (U : Root) (A : Quad) (t : ℝ) : Quad :=
  ∑ i : I,∑ b : J,A (.inr i) b •
    ∑ l,fourthSiteMatrix U (oneCoefficientFlow U t (energyTestRow U (siteTestRow i)))
      (oneCoefficientFlow U t (e b)) l

theorem fourth_row_poly (p q : J → ℝ) :
    (fun x => (returnFourth W p q x:ℂ)) ∈ phasePolys n M 4 := by
  rw [←fourth_tensor_read hν he hs]
  exact wick_tensor_mem _ _ _

theorem fourth_input_poly (A : Quad) : fourthInput W A ∈ phasePolys n M 4 :=
  Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (fourth_row_poly hν he hs _ _)

theorem fourth_input_read (A : Quad) {R : (Ph → ℂ) → ℂ} (hr : ReadsPolys 4 R) :
    R (fourthInput W A)=∑ i : I,∑ b : J,(-A (.inr i) b)*
      R (fun x => (returnFourth W (qrow i) (e b) x:ℂ)) := by
  let f := fun i : I => ∑ b : J,(-A (.inr i) b) • (fun x => (returnFourth W (qrow i) (e b) x:ℂ))
  have m (i) : f i ∈ phasePolys n M 4 :=
    Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (fourth_row_poly hν he hs _ _)
  have h := hr.sum univ (fun _ => 1) m
  simp only [one_smul,one_mul] at h
  refine h.trans (sum_congr rfl fun i _ => ?_)
  exact hr.sum _ _ (fun _ => fourth_row_poly hν he hs _ _)

/-- R12 §3 at fixed time. The input is the remainder in return_separation. -/
theorem fourth_output_projection (A : Quad) {t : ℝ} (ht : 0≤t) :
    IsHarmonicTwo W (hartreePerturbation C (H t (fourthInput W A)))
      (fourthWick W (fourthOutput W A t)) := by
  let f := fun i b => -(hartreePerturbation C
    (fun x => (returnFourth W (S t (qrow i)) (S t (e b)) x:ℂ)))
  have h : hartreePerturbation C (H t (fourthInput W A))=
      ∑ i : I,∑ b : J,A (.inr i) b • f i b := by
    funext x
    have r : ReadsPolys 6 (fun g : Ph → ℂ => g x) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    rw [fourth_input_read hν he hs A ((r.force (k:=4) C).harmonic hν he hs ht)]
    simp only [fourth_transition hν he hs ht,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      f,Pi.neg_apply,mul_neg,neg_mul]
  rw [h]
  exact fourth_projection_sum fun i => fourth_projection_sum fun b =>
    fourth_projection_scale _ (fourth_momentum_projection hν he hs _ _)

end
end SlabHeat3D
