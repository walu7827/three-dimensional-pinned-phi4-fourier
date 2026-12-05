import SlabHeat3D.BareSecondForce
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
local notation "Sq" => Matrix J J ℂ
local notation "U" => bareRoot ν n M
local notation "Ph" => Phase n M
local notation "aRow" => (fun i : I => energyTestRow U (siteTestRow i))

theorem bare_cross_change (A : Sq) (p r : I → J → ℝ) (q : J → J → ℝ) (V W : Matrix I I ℝ) (x y : Ph)
    (e : energyChart V x=energyChart W y) :
    bareCrossRead V A p q r x=bareCrossRead W A p q r y := by
  simp only [bareCrossRead,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,fourthCube,fourthTriple,
    chart_read_value,e]

theorem bare_cross_continuous (A : Sq) (p r : I → J → ℝ) (q : J → J → ℝ) (V : Matrix I I ℝ) : Continuous (bareCrossRead V A p q r) := by
  change Continuous (fun x => bareCrossRead V A p q r x)
  simp only [bareCrossRead,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,fourthCube,fourthTriple]
  fun_prop

theorem bare_second_continuous (hν : 0<ν) (f : PacketPoint → ℂ) (X t : ℝ) :
    Continuous (fun z : J → ℝ => bareSecondForce ν f X t (decodeEnergy U⁻¹ z)) := by
  rw [bare_second_force hν]
  exact (bare_cross_continuous _ _ _ _ _).comp (decodeEnergy U⁻¹).toContinuousLinearMap.continuous

/-- Only the evaluation coordinates change in this Gaussian projection.
The three sets of rows are those of the bare periodic board. -/
theorem bare_second_projection (hν : 0<ν) (f : PacketPoint → ℂ) (X t : ℝ)
    (s : (3:ℝ)*0<1^4) :
    let V := hartreeEnergyRoot n M zero_lt_one zero_le_one (le_refl (0:ℝ)) s
    IsHarmonicTwo V (fun x => bareSecondForce ν f X t (decodeEnergy U⁻¹ (energyChart V x)))
      (fourthWick V (bareCrossMatrix (bareBranchBoard f X)
        (barePositionAt ν t) (bareUnitAt ν t) aRow)) := by
  intro V
  rw [bare_second_force hν]
  have e (x : Ph) : energyChart U (decodeEnergy U⁻¹ (energyChart V x))=energyChart V x :=
    chart_decode_energy _ _ (bare_inverse_id hν).2.1 _
  have v (x : Ph) := bare_cross_change (bareBranchBoard f X) (barePositionAt ν t) aRow (bareUnitAt ν t) U V _ _ (e x)
  simp_rw [v]
  exact bare_cross_projection zero_lt_one (le_refl (0:ℝ)) s _ _ _ _

end
end SlabHeat3D
