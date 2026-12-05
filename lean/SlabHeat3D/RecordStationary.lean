import SlabHeat3D.HarmonicQuadraticInput
import SlabHeat3D.NativeTwoTime
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "Ph" => Phase n M
local notation "ρ" => referenceGibbs U
local notation "vH" => hartreeProfile n M hν oneSpring he hs
open ProbabilityTheory
local notation "Ω" => PreparedSample n M
local notation "μ" => Measure.prod ρ (bathLaw M)
local notation "TG" => Function.HasTemperateGrowth
local notation "D" => decodeEnergy U⁻¹

/-- Measurable version of the actual OU endpoint, affine in the initial state. -/
def recordEndpoint (W : Root) (t : ℝ) (z : Ω) :=
  decodeEnergy W⁻¹ (fun i => freeEnergyLeg W t i z.1+noiseEnergyLeg W t i z.2)

theorem record_endpoint_ae :
    ∀ᵐ w ∂bathLaw M,∀ (x : Ph) (t : ℝ),
      recordEndpoint U t (x,w)=referencePath U (x,w) t := by
  filter_upwards [reference_energy_path (n:=n) (M:=M) hν oneSpring he hs] with w hw
  intro x t
  unfold recordEndpoint
  simp_rw [←hw]
  exact decode_energy_chart _ _ (physical_energy_root_inverse hν oneSpring he hs).1 _

theorem record_endpoint_law {t : ℝ} (ht : 0≤t) :
    MeasurePreserving (recordEndpoint U t) μ ρ := by
  letI := harmonic_probability (n:=n) (M:=M) hν oneSpring he hs
  have f := free_energy_block (n:=n) (M:=M) hν oneSpring he hs t (id : J → J)
  have g := noise_energy_block U ht (id : J → J)
  have k := chart_normal_block (n:=n) (M:=M) hν oneSpring he hs (id : J → J)
  have eq := (f.independent_sum g).map_eq k (fun i j => by
    rw [f.independent_pair g,chart_normal_pair hν oneSpring he hs,
      noise_energy_pair hν oneSpring he hs ht]
    unfold freeEnergyLeg
    rw [reference_normal_pair hν oneSpring he hs]
    exact (dual_pair_balance hν oneSpring he hs _ _ t).symm)
  have m := measurable_pi_lambda _ (f.independent_sum g).meas
  have d : Measurable D := (D).toContinuousLinearMap.continuous.measurable
  refine ⟨d.comp m,?_⟩
  refine (Measure.map_map d m).symm.trans ?_
  rw [eq,Measure.map_map d
    (measurable_pi_lambda _ k.meas)]
  have a : D ∘ energyChart U=id :=
    funext (decode_energy_chart _ _ (physical_energy_root_inverse hν oneSpring he hs).1)
  change (ρ).map (D ∘ energyChart U)=ρ
  rw [a,Measure.map_id]

end
end SlabHeat3D
