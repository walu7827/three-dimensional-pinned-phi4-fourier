import SlabHeat3D.BareDisplacement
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

def bareInitialSide (h : PacketPoint → ℂ) (z : PacketPoint) (j : Bool) :=
  -branchMatrix h z true j

def bareSpatialPair (ν : ℝ) (f : PacketPoint → ℂ) (X t : ℝ)
    (V : PacketPoint → Bool → ℂ) (n M : ℕ) [NeZero M] :=
  ∑ d : Site n M,bareDisplacement X (barePositionSide ν 0) V
    (barePositionSide ν t) (bareWorkSide ν f t) d

/-- The first pairing in (78), before its external minus sign. -/
theorem bare_work_spatial (hν : 0<ν) (h f : PacketPoint → ℂ) (X t : ℝ) :
    bareWorkPair ν h f X t n M=bareSpatialPair ν f X t (bareInitialSide h) n M := by
  rw [bare_work_kernel hν]
  exact bare_per_site_displacement hν f X t
    (bare_action_neg (bare_action_branch (n:=n) (M:=M) h X)) true

/-- The undifferentiated endpoint in (78), with the single-contraction
row on the left and the transported force on the right. -/
theorem bare_end_spatial (hν : 0<ν) (h f : PacketPoint → ℂ) (X t : ℝ) :
    bareEndpointPair ν h f X t n M=bareSpatialPair ν f X t (bareEndSide ν h) n M := by
  rw [bare_endpoint_kernel hν,funext (bare_end_side_row hν (bareBranchBoard h X))]
  exact bare_per_site_displacement hν f X t
    (bare_action_mul (bare_action_position (n:=n) (M:=M) hν X 0) (bare_action_branch h X)) false

theorem bare_spatial_integral (hν : 0<ν) (h f : PacketPoint → ℂ) (X : ℝ)
    {L : ℝ} (p : 0≤L) :
    (∫ t in Ioc 0 L,(∫ z,bareForceIntegrand ν h f X t z ∂energyNormal J)/(slabVolume n M:ℂ))=
      -(∫ t in Ioc 0 L,bareSpatialPair ν f X t (bareInitialSide h) n M)+
        bareSpatialPair ν f X L (bareEndSide ν h) n M := by
  rw [bare_integrated_parts hν h f X p]
  simp_rw [bare_work_spatial hν,bare_end_spatial hν]

/-- Insert the two displacement sums into the same iterated limit.
No interchange of the two limits or separate convergence is used. -/
theorem bare_spatial_ray_limit {m : ℕ → ℕ} [∀ n,NeZero (m n)] (hν : 0<ν)
    {L : ℝ} {F : Bool → Bool → PacketPoint → ℂ} {f : PacketPoint → ℂ}
    (a : BarePartsLimit m ν L F f) :
    ∀ᵐ X ∂cellLaw,∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode),
      let h := scalarPolynomial T
      let p := fun j => scalarPolynomial (bareRayModes F j)
      let read := fun g => ∫ k : SlabWave,h (X,k)*
        (∫ s in Ioc 0 L,bareDiagonal ν (branchMatrix g) s (X,k)) ∂waveLaw
      (∀ j,Tendsto (fun n =>
        -(∫ s in Ioc 0 L,bareSpatialPair ν (p j) X s (bareInitialSide h) n (m n))+
          bareSpatialPair ν (p j) X L (bareEndSide ν h) n (m n)) atTop (𝓝 (read (p j)))) ∧
      Tendsto (fun j => read (p j)) atTop (𝓝 (read f)) := by
  unfold BarePartsLimit at a
  simp only [bare_work_spatial hν,bare_end_spatial hν] at a
  exact a

end
end SlabHeat3D
