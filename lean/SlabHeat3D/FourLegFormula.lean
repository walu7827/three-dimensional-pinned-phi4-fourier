import SlabHeat3D.RecordRows
import SlabHeat3D.FourIntegrable
import SlabHeat3D.FourCosine
import SlabHeat3D.SignedFourAverage
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
local notation "Fn" => PacketPoint → ℂ

def fourPhaseIntegral (ν u ℓ l q X : ℝ) :=
  (-3/32:ℂ)*∑ s,∫ k,fourPhaseTerm ν u ℓ l q X s k ∂freeLaw

def fourCosIntegral (ν u ℓ l q X : ℝ) :=
  (-3/32:ℂ)*∑ s,∫ k,fourCosTerm ν u ℓ l q X s k ∂freeLaw

theorem four_cos_integrable {ν : ℝ} (p : 0<ν) (u ℓ l q X : ℝ) (s : FourSigns) :
    Integrable (fourCosTerm ν u ℓ l q X s) freeLaw := by
  have a := four_phase_integrable p u ℓ l q X
  simp_rw [show fourCosTerm ν u ℓ l q X s=fun k =>
    (fourPhaseTerm ν u ℓ l q X s k+fourPhaseTerm ν u ℓ l q X (flipSigns s) k)/2
      from funext (four_cos_pair _ _ _ _ _ _ _)]
  exact ((a s).add (a (flipSigns s))).div_const _

theorem phase_eq_cos {ν : ℝ} (p : 0<ν) (u ℓ l q X : ℝ) :
    fourPhaseIntegral ν u ℓ l q X=fourCosIntegral ν u ℓ l q X := by
  rw [fourPhaseIntegral,fourCosIntegral,
    ←integral_finset_sum _ (fun s _ => four_phase_integrable p u ℓ l q X s),
    ←integral_finset_sum _ (fun s _ => four_cos_integrable p u ℓ l q X s)]
  simp_rw [four_cos_sum]

/-- R6 (53) at every interior X, with the same three free Haar waves
for all four polarizations and both slot choices. -/
theorem four_leg_formula {ν : ℝ} (p : 0<ν) (u ℓ l q : ℝ) {X : ℝ} (h : X ∈ Ioo (0:ℝ) 1) :
    localContraction (lineSymbol ν u) (physicalRecordSymbol ν ℓ l q) X=
      fourPhaseIntegral ν u ℓ l q X := by
  obtain ⟨K,k,a⟩ := record_rows p u ℓ l q h
  rw [pair_average_integral k a]
  change (∫ z,(24/4^2:ℂ)*∑ i,∑ j,pairedProduct (recordLine ν u ℓ l q) X i j z ∂freeLaw)=_
  simp_rw [signed_four_average p]
  rw [integral_const_mul,integral_finset_sum _ (fun s _ => four_phase_integrable p u ℓ l q X s)]
  rfl

end
end SlabHeat3D
