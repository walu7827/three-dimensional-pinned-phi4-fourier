import SlabHeat3D.BareContractedRows
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Ph" => Phase n M
local notation "Sq" => Matrix J J ℂ
local notation "TG" => Function.HasTemperateGrowth
local notation "unitRow" => (fun b : J => (Pi.single b 1 : J → ℝ))
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "ρ" => referenceGibbs W
local notation "D" => decodeEnergy W⁻¹
local notation "U" => bareRoot ν n M
local notation "aRow" => (fun i : I => energyTestRow U (siteTestRow i))

def bareWorkRows (H : Sq) (i : I) (b : J) := -H (.inr i) b

def bareEndRows (ν : ℝ) (H : Sq) (i : I) :=
  bareReducedRow H (energyTestRow (bareRoot ν n M) (siteTestRow i))

/-- The polynomial ∑ᵢ :qᵢ³(aᵢᵀ T(h) Z′): in the original physical state. -/
def bareEndFourth (ν : ℝ) (h : PacketPoint → ℂ) (X : ℝ) :=
  bareRowSum (bareRoot ν n M) (fun i => energyTestRow (bareRoot ν n M) (siteTestRow i))
    unitRow (bareEndRows ν (bareBranchBoard h X))

include hν

theorem bare_rows_chart (V : Matrix I I ℝ) (x : Ph) :
    energyChart U (bareRechart ν V x)=energyChart V x := by
  simp only [bareRechart,ContinuousLinearMap.comp_apply,encode_chart]
  exact chart_decode_energy _ _ (bare_inverse_id hν).2.1 _

theorem bare_rows_change (V : Matrix I I ℝ) (p : I → J → ℝ) (q : J → J → ℝ)
    (A : I → J → ℂ) (x : Ph) :
    bareRowSum U p q A (bareRechart ν V x)=bareRowSum V p q A x := by
  simp only [bareRowSum,bareFourthRead,returnFourth,recordWick,chart_read_value,bare_rows_chart hν]

theorem bare_force_rows (f : PacketPoint → ℂ) (X : ℝ) (x : Ph) :
    bareForce ν f X x=bareRowSum U aRow unitRow (bareWorkRows (bareBranchBoard f X)) x := by
  rw [bare_fourth_force hν]
  simp only [fourthInput,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,bareRowSum,bareFourthRead,bareWorkRows]

theorem bare_flow_rows (f : PacketPoint → ℂ) (X t : ℝ) (x : Ph) :
    bareForce ν f X (bareState ν t x)=bareRowSum U (barePositionAt ν t) (bareUnitAt ν t)
      (bareWorkRows (bareBranchBoard f X)) x := by
  rw [bare_force_rows hν]
  simp only [bareRowSum,bareFourthRead,bare_fourth_transport hν,barePositionAt,bareUnitAt]

theorem bare_quartic_rows (x : Ph) :
    bareQuartic ν x=(1/4:ℂ)*∑ i,bareFourthRead U (aRow i) (aRow i) x := by
  unfold bareQuartic
  congr 1
  apply sum_congr rfl
  intro i _
  rw [bareFourthRead,returnFourth,recordWick,wickLeft,bare_position_read hν,bare_position_variance hν]
  unfold bareVariance
  congr 1
  ring

theorem bare_endpoint_chart (V : Matrix I I ℝ) (h f : PacketPoint → ℂ) (X t : ℝ) (x : Ph) :
    bareEndpoint ν h f X t (bareRechart ν V x)=
      bareQQuartic V (bareBranchBoard h X) aRow x*
      bareRowSum V (barePositionAt ν t) (bareUnitAt ν t) (bareWorkRows (bareBranchBoard f X)) x := by
  rw [bareEndpoint,bare_quartic_rows hν,bare_flow_rows hν,bare_rows_change hν]
  simp only [bareQuadratic,bareQQuartic,bareFourthRead,returnFourth,recordWick,
    chart_read_value,bare_rows_chart hν,mul_assoc]

end
end SlabHeat3D
