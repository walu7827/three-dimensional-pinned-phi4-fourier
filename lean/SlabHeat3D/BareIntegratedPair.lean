import SlabHeat3D.BarePairTime
import SlabHeat3D.BareFinitePair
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

local notation "Z" => EuclideanSpace ℝ J
local notation "γ" => energyNormal J

/-- Integrate the finite periodic identity on the fixed short interval
of R13 (115). No volume or large-time limit has been taken. -/
theorem bare_integrated_pair (hν : 0<ν) (h f : PacketPoint → ℂ) (X L : ℝ) :
    let b := fun t => (∫ z : Z,bareForceIntegrand ν h f X t z ∂γ)/(slabVolume n M:ℂ)
    IntegrableOn b (Ioc 0 L) ∧
    (∫ t in Ioc 0 L,b t)=normalWickPair (n:=n) (M:=M) (bareBranchBoard h X)
      (periodicIntegral ν L (bareBranchBoard f X)) := by
  intro b
  have v := bare_wick_time (n:=n) (M:=M) (bareBranchBoard h X)
    (periodicOutput ν (bareBranchBoard f X)) L (periodic_output_cont _ _)
  have e : b=fun t => normalWickPair (n:=n) (M:=M) (bareBranchBoard h X)
      (periodicOutput ν (bareBranchBoard f X) t) := funext fun t => (bare_finite_pair hν h f X t).2
  rw [e]
  exact v

/-- The identical fixedBoard matrices occur in the size-first Wick
reading. Their two slots use the same X and the same periodic board. -/
theorem bare_polynomial_pair (hν : 0<ν) {ι κ : Type} [Fintype ι] [Fintype κ]
    (T : ι → ScalarMode) (P : κ → ScalarMode) (X L : ℝ) :
    (∫ t in Ioc 0 L,(∫ z : Z,bareForceIntegrand ν (scalarPolynomial T) (scalarPolynomial P)
      X t z ∂γ)/(slabVolume n M:ℂ))=
        normalWickPair (n:=n) (M:=M) (fixedBoard (branchPolynomial T) X)
          (periodicIntegral ν L (fixedBoard (branchPolynomial P) X)) := by
  rw [←bare_branch_polynomial,←bare_branch_polynomial]
  exact (bare_integrated_pair hν _ _ X L).2

end
end SlabHeat3D
