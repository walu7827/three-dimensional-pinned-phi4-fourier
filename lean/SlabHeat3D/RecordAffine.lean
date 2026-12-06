import SlabHeat3D.RecordStationary
import SlabHeat3D.RecordCovariance
import SlabHeat3D.WickStep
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

theorem record_affine (v : J → ℝ) (t : ℝ) (w : BathSample M) :
    ∃ c : ℝ,∀ x,chartRead U v (recordEndpoint U t (x,w))=
      chartRead U (oneCoefficientFlow U t v) x+c := by
  refine ⟨∑ i,v i*noiseEnergyLeg U t i w,?_⟩
  intro x
  rw [chart_read_value,recordEndpoint,chart_decode_energy _ _
    (physical_energy_root_inverse hν oneSpring he hs).2.1,chart_read_value]
  simp only [dotProduct,freeEnergyLeg,mul_add,sum_add_distrib]
  congr 1
  simp only [←coefficient_entry_apply U t v,sum_mul,mul_sum,coefficientEntry]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem record_endpoint_step (v r : J → ℝ) (t : ℝ) (w : BathSample M) :
    WickStep (D r) (fun x => chartRead U v (recordEndpoint U t (x,w)))
      (fun _ => oneCoefficientFlow U t v ⬝ᵥ r) := by
  obtain ⟨c,e⟩ := record_affine hν he hs v t w
  simp_rw [e]
  exact (WickStep.affine _ _ _).replace (fun _ => chart_read_direction hν he hs _ _)

end
end SlabHeat3D
