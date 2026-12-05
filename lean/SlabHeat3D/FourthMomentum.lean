import SlabHeat3D.FourthProjection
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
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))
open ProbabilityTheory
local notation "D" => decodeEnergy W⁻¹

/-- Both minus signs in B P^H B will cancel. This matrix represents
minus the second B on a single propagated fourth row, at site l. -/
def fourthSiteMatrix (U : Root) (p q : J → ℝ) (l : I) : Quad :=
  let r := energyTestRow U (siteTestRow l)
  ((3*p (.inr l):ℝ):ℂ) • fourthCrossMatrix p q r+
    (q (.inr l):ℂ) • fourthCrossMatrix p p r

theorem fourth_momentum_value (p q : J → ℝ) (l : I) (x : Ph) :
    fderiv ℝ (fun y => (returnFourth W p q y:ℂ)) x (momentumDirection l)=
      ((3*p (.inr l)*fourthTriple W p q x+q (.inr l)*fourthTriple W p p x:ℝ):ℂ) := by
  have u : D (prow l)=momentumDirection l := by
    ext i <;> simp [decodeEnergy,momentumDirection,Pi.single_apply,Matrix.mulVec,dotProduct]
  rw [←u,fourth_complex_step (fourth_row_step hν he hs p q (prow l)),
    dotProduct_single,dotProduct_single,mul_one,mul_one]

theorem fourth_momentum_projection (p q : J → ℝ) :
    IsHarmonicTwo W (-(hartreePerturbation C (fun x => (returnFourth W p q x:ℂ))))
      (fourthWick W (∑ l,fourthSiteMatrix W p q l)) := by
  have a (l : I) := fourth_projection_add
    (fourth_projection_scale ((3*p (.inr l):ℝ):ℂ) (fourth_cross_projection hν he hs p q (qrow l)))
    (fourth_projection_scale (q (.inr l):ℂ) (fourth_cross_projection hν he hs p p (qrow l)))
  refine Eq.mp (congrArg (fun f => IsHarmonicTwo W f (fourthWick W (∑ l,fourthSiteMatrix W p q l)))
    ?_) (fourth_projection_sum a)
  funext x
  simp only [Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,
    hartreePerturbation,←sum_neg_distrib,fourth_momentum_value hν he hs,fourthCube,
    site_read hν he hs,site_record_variance hν he hs]
  exact sum_congr rfl fun l _ => by push_cast; ring

end
end SlabHeat3D
