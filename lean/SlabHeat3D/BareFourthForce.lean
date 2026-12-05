import SlabHeat3D.BareInternalPair
import SlabHeat3D.BareBranchPolynomial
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
local notation "aRow" => (fun i : I => energyTestRow U (siteTestRow i))
local notation "unitRow" => (fun b : J => (Pi.single b 1 : J → ℝ))

def bareVariance (ν : ℝ) : Field n M := fun i => (barePeriodic ν n M)⁻¹ i i

def bareQuadratic (ν : ℝ) (f : PacketPoint → ℂ) (X : ℝ) (x : Ph) :=
  wickTwo (bareBranchBoard f X) (energyChart (bareRoot ν n M) x)

/-- R9 (77). B acts by the physical momentum derivative. -/
def bareForce (ν : ℝ) (f : PacketPoint → ℂ) (X : ℝ) : Ph → ℂ :=
  hartreePerturbation (bareVariance ν) (bareQuadratic ν f X)

theorem bare_fourth_force (hν : 0<ν) (f : PacketPoint → ℂ) (X : ℝ) :
    (bareForce ν f X : Ph → ℂ)=fourthInput U (bareBranchBoard f X) := by
  funext x
  rw [bareForce,hartreePerturbation,fourthInput,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  unfold bareQuadratic
  rw [force_momentum_row U (bare_branch_symmetric f X),mul_sum]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  let d := ((3*(x.1 i^2-bareVariance ν i):ℝ):ℂ)
  have e (b : J) :
      ((3*bareVariance ν i*x.1 i-x.1 i^3:ℝ):ℂ)*
        (bareBranchBoard f X (.inr i) b*(energyChart U x b:ℂ))-
        (-bareBranchBoard f X (.inr i) b)*(returnFourth U (aRow i) (unitRow b) x:ℂ)=
      -(bareBranchBoard f X (.inr i) b*(aRow i b:ℂ))*d := by
    rw [returnFourth,recordWick,wickLeft,bare_position_read hν,bare_position_variance hν,
      chart_read_value U (unitRow b),single_dotProduct,dotProduct_single]
    unfold d bareVariance
    push_cast
    ring
  apply sub_eq_zero.mp
  rw [←sum_sub_distrib]
  simp_rw [e,←sum_mul,sum_neg_distrib,bare_internal_zero hν,neg_zero,zero_mul]

/-- The polynomial tests in the per-site Wick pairing have precisely
the same force, with no finite-size remainder. -/
theorem bare_polynomial_force (hν : 0<ν) {ι : Type} [Fintype ι] (T : ι → ScalarMode) (X : ℝ) :
    (bareForce ν (scalarPolynomial T) X : Ph → ℂ)=fourthInput U (fixedBoard (branchPolynomial T) X) := by
  rw [bare_fourth_force hν,bare_branch_polynomial]

end
end SlabHeat3D
