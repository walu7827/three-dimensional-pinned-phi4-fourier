import SlabHeat3D.BarePhysicalRows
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

/-- Only the projected row remains in the actual upper endpoint of
(78). This identity also applies at t=0. -/
theorem bare_endpoint_projection (hν : 0<ν) (h f : PacketPoint → ℂ) (X t : ℝ) :
    bareEndpointPair ν h f X t n M=
      (∫ x : Ph,bareEndFourth ν h X x*bareForce ν f X (bareState ν t x) ∂bareLaw ν)/
        (slabVolume n M:ℂ) := by
  have d : (3:ℝ)*0<1^4 := by norm_num
  let V := hartreeEnergyRoot n M zero_lt_one zero_le_one (le_refl (0:ℝ)) d
  have law := (bare_rechart_map (n:=n) (M:=M) ν d).hasLaw
  have g : TG (fun x : Ph => bareEndFourth ν h X x*bareForce ν f X (bareState ν t x)) :=
    (bare_rows_growth _ _ _ _).mul (bare_flow_growth ν t (bare_force_growth ν f X))
  rw [bareEndpointPair,←law.integral_comp (bare_endpoint_growth ν h f X t).1.continuous.aestronglyMeasurable,
    ←law.integral_comp g.1.continuous.aestronglyMeasurable]
  congr 1
  simp only [Function.comp_apply,bare_endpoint_chart hν,bareEndFourth,bare_flow_rows hν,bare_rows_change hν]
  exact bare_project_rows zero_lt_one (le_refl (0:ℝ)) d _ (bare_branch_symmetric h X) _ _ _ _

/-- Keep the full board and its divisor until translation invariance
has been applied to all four lines. -/
def barePerSiteKernel (ν : ℝ) (f : PacketPoint → ℂ) (X t : ℝ) (A : I → J → ℂ) :=
  bareKernelSum (fun i => energyTestRow (bareRoot ν n M) (siteTestRow i)) unitRow A
    (barePositionAt ν t) (bareUnitAt ν t) (bareWorkRows (bareBranchBoard f X))/
      (slabVolume n M:ℂ)

theorem bare_physical_kernel (hν : 0<ν) (f : PacketPoint → ℂ) (X t : ℝ) (A : I → J → ℂ) :
    (∫ x : Ph,bareRowSum U aRow unitRow A x*bareForce ν f X (bareState ν t x) ∂bareLaw ν)/
      (slabVolume n M:ℂ)=barePerSiteKernel ν f X t A := by
  have d : (3:ℝ)*0<1^4 := by norm_num
  have law := (bare_rechart_map (n:=n) (M:=M) ν d).hasLaw
  have g : TG (fun x : Ph => bareRowSum U aRow unitRow A x*bareForce ν f X (bareState ν t x)) :=
    (bare_rows_growth _ _ _ _).mul (bare_flow_growth ν t (bare_force_growth ν f X))
  rw [←law.integral_comp g.1.continuous.aestronglyMeasurable,barePerSiteKernel]
  congr 1
  simp only [Function.comp_apply,bare_flow_rows hν,bare_rows_change hν]
  exact bare_contract_rows zero_lt_one (le_refl (0:ℝ)) d _ _ _ _ _ _

theorem bare_work_kernel (hν : 0<ν) (h f : PacketPoint → ℂ) (X t : ℝ) :
    bareWorkPair ν h f X t n M=
      barePerSiteKernel (n:=n) (M:=M) ν f X t (bareWorkRows (bareBranchBoard h X)) := by
  unfold bareWorkPair
  simp_rw [bare_force_rows hν h]
  exact bare_physical_kernel hν f X t _

theorem bare_endpoint_kernel (hν : 0<ν) (h f : PacketPoint → ℂ) (X t : ℝ) :
    bareEndpointPair ν h f X t n M=
      barePerSiteKernel (n:=n) (M:=M) ν f X t (bareEndRows ν (bareBranchBoard h X)) := by
  rw [bare_endpoint_projection hν]
  exact bare_physical_kernel hν f X t _

end
end SlabHeat3D
