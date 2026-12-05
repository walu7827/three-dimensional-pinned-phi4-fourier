import SlabHeat3D.ContactPair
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
local notation "TG" => Function.HasTemperateGrowth
local notation "D" => decodeEnergy U⁻¹
local notation "qrow" => (fun i : I => energyTestRow U (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))

theorem contact_momentum_parts (i : I) {t : ℝ} (ht : 0≤t) :
    recordD U t i=contactPair U (prow i) (qrow i) t := by
  let v := qrow i
  let H := faceTimeHessian U t (.inr i)
  have e (b : J) : (∫ x,x.1 i*energyChart U x b ∂ρ)=v b := by
    have h := chart_read_pair hν he hs v (Pi.single b 1)
    unfold v at h
    simp_rw [site_read hν he hs,chart_read_value,single_dotProduct,one_mul,dotProduct_single,mul_one] at h
    exact h
  have m (b : J) : Integrable (fun x : Ph => x.1 i*energyChart U x b) ρ := by
    simp_rw [←site_read hν he hs i]
    exact harmonic_integrable hν oneSpring he hs
      ((chartRead U v).hasTemperateGrowth.mul (energy_chart_linear_poly U b).temperate)
  have r (x : Ph) : (x.1 i:ℂ)*fderiv ℝ (recordSource U t) x (momentumDirection i)=
      ∑ b,H b*((x.1 i*energyChart U x b:ℝ):ℂ) := by
    rw [record_momentum_energy hν he hs ht,mul_sum]
    exact sum_congr rfl fun b _ => by rw [Complex.ofReal_mul]; unfold H; ring
  rw [recordD,contact_pair_hessian]
  simp_rw [r]
  have j (b : J) : Integrable (fun x : Ph => H b*((x.1 i*energyChart U x b:ℝ):ℂ)) ρ :=
    (m b).ofReal.const_mul (H b)
  rw [integral_finset_sum Finset.univ (fun b _ => j b)]
  simp_rw [integral_const_mul,integral_complex_ofReal,e]
  rw [sum_comm (f:=fun a b => faceTimeHessian U t a b*((prow i a):ℂ)*(v b:ℂ))]
  simp [Pi.single_apply,apply_ite,ite_mul,H,v]

end
end SlabHeat3D
