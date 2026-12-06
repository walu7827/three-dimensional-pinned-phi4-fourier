import SlabHeat3D.ReturnTimeBound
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
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "Root" => Matrix I I ℝ
open ProbabilityTheory
local notation "D" => decodeEnergy W⁻¹

def fourthPair (U : Root) (p q : J → ℝ) (x : Ph) :=
  chartRead U p x*chartRead U q x-p ⬝ᵥ q

def fourthTriple (U : Root) (p q : J → ℝ) (x : Ph) :=
  (chartRead U p x^2-p ⬝ᵥ p)*chartRead U q x-2*(p ⬝ᵥ q)*chartRead U p x

theorem fourth_linear_step (p v : J → ℝ) :
    WickStep (D v) (chartRead W p) (fun _ => p ⬝ᵥ v) :=
  (WickStep.linear _ _).replace (fun _ => chart_read_direction hν he hs p v)

theorem fourth_pair_step (p q v : J → ℝ) :
    WickStep (D v) (fourthPair W p q)
      (fun x => (p ⬝ᵥ v)*chartRead W q x+(q ⬝ᵥ v)*chartRead W p x) :=
  (((fourth_linear_step hν he hs p v).mul (fourth_linear_step hν he hs q v)).sub
    (.constant _ (p ⬝ᵥ q))).replace (fun _ => by ring)

theorem fourth_triple_step (p q v : J → ℝ) :
    WickStep (D v) (fourthTriple W p q)
      (fun x => 2*(p ⬝ᵥ v)*fourthPair W p q x+(q ⬝ᵥ v)*fourthPair W p p x) := by
  have a := fourth_linear_step hν he hs p v
  have b := fourth_linear_step hν he hs q v
  exact ((((a.sq.sub (.constant _ (p ⬝ᵥ p))).mul b).sub
    (a.scale (2*(p ⬝ᵥ q))))).replace (fun _ => by unfold fourthPair; ring)

theorem fourth_row_step (p q v : J → ℝ) :
    WickStep (D v) (returnFourth W p q)
      (fun x => 3*(p ⬝ᵥ v)*fourthTriple W p q x+(q ⬝ᵥ v)*fourthTriple W p p x) := by
  have a := fourth_linear_step hν he hs p v
  have b := fourth_linear_step hν he hs q v
  exact ((wick_left_steps (p ⬝ᵥ p) a b).1.sub
    ((a.sq.sub (.constant _ (p ⬝ᵥ p))).scale (3*(p ⬝ᵥ q)))).replace
      (fun _ => by unfold wickFirst fourthTriple; ring)

theorem fourth_complex_step {v : Ph} {f g : Ph → ℝ} (a : WickStep v f g) (x : Ph) :
    fderiv ℝ (fun y => (f y:ℂ)) x v=(g x:ℂ) := by
  rw [←show Complex.ofRealCLM ∘ f=(fun y => (f y:ℂ)) from rfl,
    (Complex.ofRealCLM.hasFDerivAt.comp x
      (a.growth.1.differentiable (by simp) x).hasFDerivAt).fderiv,←a.value]
  rfl

end
end SlabHeat3D
