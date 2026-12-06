import SlabHeat3D.BareRotationPair
import SlabHeat3D.BareSymmetricForce
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M] {ν : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "U" => bareRoot ν n M
local notation "Ph" => Phase n M
local notation "unitRow" => (fun b : J => (Pi.single b 1 : J → ℝ))

def barePositionAt (ν t : ℝ) (i : I) :=
  bareLeg ν t (energyTestRow (bareRoot ν n M) (siteTestRow i))

def bareUnitAt (ν t : ℝ) (b : J) := bareLeg ν t (unitRow b)

theorem bare_fourth_transport (hν : 0<ν) (t : ℝ) (p q : J → ℝ) (x : Ph) :
    returnFourth U p q (bareState ν t x)=returnFourth U (bareLeg ν t p) (bareLeg ν t q) x := by
  simp only [returnFourth,recordWick,bare_leg_read hν,bare_leg_pair hν]

/-- P_s^0 W_f. Orthogonality transports the subtractions as well as
the homogeneous product. There is no bath or stochastic average. -/
theorem bare_force_flow (hν : 0<ν) (f : PacketPoint → ℂ) (X t : ℝ) (x : Ph) :
    bareForce ν f X (bareState ν t x)=
      normalTensorRead (energyChart U x)
        (bareForceTensor (bareBranchBoard f X) (barePositionAt ν t) (bareUnitAt ν t)) := by
  rw [bare_fourth_force hν,bare_force_tensor_read]
  simp only [fourthInput,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,bare_fourth_transport hν,
    barePositionAt,bareUnitAt]

theorem bare_momentum_step (V : Matrix I I ℝ) (p q : J → ℝ) (l : I) :
    WickStep (momentumDirection l) (returnFourth V p q)
      (fun x => 3*p (.inr l)*fourthTriple V p q x+q (.inr l)*fourthTriple V p p x) := by
  have h (v : J → ℝ) : WickStep (momentumDirection l) (chartRead V v) (fun _ => v (.inr l)) := by
    apply (WickStep.linear _ _).replace
    intro _
    simp [chartRead,ContinuousLinearMap.sum_apply,energy_leg_momentum,mul_ite]
  have a := h p
  have b := h q
  exact ((wick_left_steps (p ⬝ᵥ p) a b).1.sub
    ((a.sq.sub (.constant _ (p ⬝ᵥ p))).scale (3*(p ⬝ᵥ q)))).replace
      (fun _ => by unfold wickFirst fourthTriple; ring)

end
end SlabHeat3D
