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

def chartRead (W : Root) (v : J → ℝ) : Ph →L[ℝ] ℝ :=
  ∑ i,v i • energyLeg W i

theorem chart_read_value (W : Root) (v : J → ℝ) (x : Ph) :
    chartRead W v x=v ⬝ᵥ energyChart W x := by
  simp only [chartRead,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rfl

theorem chart_read_direction (v w : J → ℝ) :
    chartRead U v (D w)=v ⬝ᵥ w := by
  rw [chart_read_value,chart_decode_energy _ _ (physical_energy_root_inverse hν oneSpring he hs).2.1]

theorem record_parts (v : J → ℝ) {f : Ph → ℝ} (hf : TG f) :
    (∫ x,f x*chartRead U v x ∂ρ)=(∫ x,fderiv ℝ f x (D v) ∂ρ) := by
  have e : v=∑ i,v i • (Pi.single i 1 : J → ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  have a (x : Ph) : fderiv ℝ f x (D v)=∑ i,v i*fderiv ℝ f x (D (Pi.single i 1)) := by
    conv_lhs => rw [e]
    simp [map_sum]
  simp_rw [chart_read_value,dotProduct,mul_sum,mul_left_comm (f _) (v _),a]
  rw [integral_finset_sum _ (fun i _ => (harmonic_integrable hν oneSpring he hs
    (hf.mul (energy_chart_linear_poly U i).temperate)).const_mul (v i)),
    integral_finset_sum _ (fun i _ => (harmonic_integrable hν oneSpring he hs
      (phase_direction_temperate hf (D (Pi.single i 1)))).const_mul (v i))]
  simp_rw [integral_const_mul,harmonic_parts hν oneSpring he hs _ hf]

end
end SlabHeat3D
