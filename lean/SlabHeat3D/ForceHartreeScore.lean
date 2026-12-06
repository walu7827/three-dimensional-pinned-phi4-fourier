import SlabHeat3D.ForceGapRows
import SlabHeat3D.CubicDirection
import SlabHeat3D.StaticScore
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "G" => gibbs n M ν 1 ε
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "H" => harmonicTransition W
local notation "Root" => Matrix I I ℝ
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))
open ProbabilityTheory
local notation "Ω" => PreparedSample n M
local notation "μ" => Measure.prod G (bathLaw M)
local notation "D" => decodeEnergy W⁻¹
local notation "S" => oneCoefficientFlow W
local notation "E" => recordEndpoint W
local notation "V" => slabVolume n M
local notation "e" => (fun a : J => (Pi.single a 1 : J → ℝ))

/-- R10 (84) tested on an arbitrary energy row. The derivative in
physical coordinates is D_H⁻¹ p and the correction uses only its position part. -/
theorem force_hartree_score (p : J → ℝ) (x : Ph) :
    fderiv ℝ (energy ν 1 ε) x (D p)=
      chartRead W p x+ε*cubicDirection C (D p).1 x := by
  have a : fderiv ℝ (staticEnergy ν 1 ε C 0) x (D p)=chartRead W p x := by
    have h : (∑ i,p i • e i)=p := by
      funext j
      simp [sum_apply,Pi.single_apply,mul_ite]
    conv_lhs => rw [←h]
    simp only [map_sum,map_smul,smul_eq_mul,harmonic_static_score hν unitSpring he hs,
      chart_read_value,dotProduct]
  rw [static_energy_direction] at a
  have h : (∑ j,ε*(3*C j*x.1 j-x.1 j^3)*(D p).1 j)= -ε*cubicDirection C (D p).1 x := by
    rw [cubicDirection,mul_sum]
    exact sum_congr rfl fun j _ => by unfold centeredCubic; ring
  rw [h] at a
  linear_combination a

theorem force_gap_score (p q : J → ℝ) :
    forceGap W ν ε p q= -ε*(∫ x,cubicDirection C (D p).1 x*chartRead W q x ∂G) := by
  letI := gibbs_probability (n:=n) (M:=M) hν unitSpring he
  have h := gibbs_direction_ibp hν unitSpring he (D p) (Function.HasTemperateGrowth.const (1:ℝ))
    (chartRead W q).hasTemperateGrowth
  simp only [(WickStep.constant (D p) 1).value,one_mul,sub_zero,
    (chartRead W q).fderiv,chart_read_direction hν he hs,force_hartree_score hν he hs,
    integral_const,probReal_univ,one_smul,dotProduct_comm q p,add_mul,mul_assoc ε] at h
  have a := (physical_temperate_integrable hν unitSpring he
    ((chartRead W p).hasTemperateGrowth.mul (chartRead W q).hasTemperateGrowth)).1
  have b := (physical_temperate_integrable hν unitSpring he
    ((cubic_direction_growth C (D p).1).mul (chartRead W q).hasTemperateGrowth)).1
  change p ⬝ᵥ q=(∫ x,chartRead W p x*chartRead W q x+
    ε*(cubicDirection C (D p).1 x*chartRead W q x) ∂G) at h
  have j : Integrable (fun x => chartRead W p x*chartRead W q x) G := a
  have k : Integrable (fun x => cubicDirection C (D p).1 x*chartRead W q x) G := b
  rw [integral_add j (k.const_mul _),integral_const_mul] at h
  unfold forceGap
  linear_combination -h

/-- The harmonic mixed moment vanishes because the very same
self-consistent variance is used in the cubic. -/
theorem force_harmonic_zero (i j : I) :
    (∫ x,centeredCubic C i x*x.1 j ∂ρ)=0 := by
  let d := D (qrow i)
  have a := WickStep.linear d (chartRead W (qrow j))
  have h := wick_three_transfer hν he hs (qrow i) a
    (WickStep.constant d _) (WickStep.constant d 0)
  simpa only [site_read hν he hs,site_record_variance hν he hs,integral_zero,
    centeredCubic,mul_comm] using h

end
end SlabHeat3D
