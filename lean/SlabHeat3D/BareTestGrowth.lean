import SlabHeat3D.BareQuartic
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ
variable {ν : ℝ}
local notation "U" => bareRoot ν n M
local notation "Ph" => Phase n M
local notation "Z" => EuclideanSpace ℝ J
local notation "TG" => Function.HasTemperateGrowth
local notation "γ" => energyNormal J

theorem bare_flow_growth (ν t : ℝ) {f : Ph → ℂ} (h : TG f) :
    TG (fun x => f (bareState ν t x)) := by
  simp_rw [←bare_flow_apply]
  exact h.comp (bareFlowMap (n:=n) (M:=M) ν t).hasTemperateGrowth

theorem bare_quadratic_growth (ν : ℝ) (h : PacketPoint → ℂ) (X : ℝ) :
    TG (bareQuadratic (n:=n) (M:=M) ν h X) := by
  have a (j : J) : TG (fun x => (energyChart (bareRoot ν n M) x j:ℂ)) :=
    bare_complex_growth (energyLeg (bareRoot ν n M) j).hasTemperateGrowth
  unfold bareQuadratic wickTwo
  apply (Function.HasTemperateGrowth.const _).mul
  exact Function.HasTemperateGrowth.sum fun i _ => Function.HasTemperateGrowth.sum fun j _ =>
    (Function.HasTemperateGrowth.const _).mul (((a i).mul (a j)).sub (Function.HasTemperateGrowth.const _))

theorem bare_perturbation_growth (ν : ℝ) {f : Ph → ℂ} (h : TG f) :
    TG (hartreePerturbation (bareVariance ν) f) :=
  Function.HasTemperateGrowth.sum fun i _ => (bare_kick_growth ν i).mul
    (bare_direction_growth h (momentumDirection i))

theorem bare_force_growth (ν : ℝ) (f : PacketPoint → ℂ) (X : ℝ) :
    TG (bareForce (n:=n) (M:=M) ν f X) :=
  bare_perturbation_growth ν (bare_quadratic_growth ν f X)

theorem bare_second_growth (ν : ℝ) (f : PacketPoint → ℂ) (X t : ℝ) :
    TG (bareSecondForce (n:=n) (M:=M) ν f X t) :=
  bare_perturbation_growth ν (bare_flow_growth ν t (bare_force_growth ν f X))

end
end SlabHeat3D
