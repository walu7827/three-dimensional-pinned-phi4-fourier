import SlabHeat3D.HartreePhysicalDrift
import SlabHeat3D.SitePositionMoments
import SlabHeat3D.GibbsGreen
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)

include hν hg he in
theorem position_test_integrable {f : Ph → ℝ} (hf : Function.HasTemperateGrowth f) :
    Integrable f G := (physical_temperate_integrable hν hg he hf).1

include hν hg he in
theorem position_score_ibp (z : Conf) {f : Ph → ℝ} (hf : Function.HasTemperateGrowth f) :
    (∫ x,fderiv ℝ f x (z,0) ∂G) =
    ∫ x,fderiv ℝ (energy ν g ε) x (z,0)*f x ∂G := by
  simpa using gibbs_direction_ibp hν hg he (z,0) (Function.HasTemperateGrowth.const (1:ℝ)) hf

theorem position_power_direction (i : I) (m : ℕ) (x : Ph) (z : Conf) :
    fderiv ℝ (fun y : Ph => y.1 i ^ m) x (z,0) = (m:ℝ)*x.1 i^(m-1)*z i := by
  let L : Ph →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ Conf Conf)
  change fderiv ℝ (fun y => L y ^ m) x (z,0)=_
  rw [fderiv_fun_pow (𝕜:=ℝ) (x:=x) (f:=L) m L.differentiableAt,L.fderiv,ContinuousLinearMap.smul_apply,nsmul_eq_mul,smul_eq_mul]
  rfl

def positionMoment (ν g ε : ℝ) (i j : I) (m l : ℕ) :=
  ∫ x : Ph,x.1 i^m*x.1 j^l ∂gibbs n M ν g ε

include hν hg he in
theorem position_monomial_integrable (i j : I) (m l : ℕ) :
    Integrable (fun x : Ph => x.1 i^m*x.1 j^l) G :=
  position_test_integrable hν hg he (((phase_position_temperate i).pow m).mul
    ((phase_position_temperate j).pow l))

include hν hg he in
theorem position_power_ward (i j : I) (m : ℕ) :
    (K *ᵥ fun a => positionMoment ν g ε i a m 1) j + ε*positionMoment ν g ε i j m 3 =
      (m*(∫ x : Ph,x.1 i^(m-1) ∂G))*(Pi.single i (1:ℝ) : Conf) j := by
  have h := position_score_ibp hν hg he (Pi.single j 1)
    (f:=fun x : Ph => x.1 i^m) ((phase_position_temperate i).pow m)
  have eq (x : Ph) : fderiv ℝ (energy ν g ε) x (Pi.single j 1,0)*x.1 i^m =
      (∑ a,K j a*(x.1 i^m*x.1 a^1))+ε*(x.1 i^m*x.1 j^3) := by
    change positionD j (energy ν g ε) x*_ = _
    rw [physical_quartic_force_difference,physical_harmonic_stiffness_force]
    simp only [mulVec,dotProduct,pow_one,add_mul,Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro a _
      ring
    · ring
  have hint (a : I) := (position_monomial_integrable hν hg he i a m 1).const_mul (K j a)
  simp_rw [position_power_direction,eq] at h
  rw [integral_mul_const,integral_const_mul,integral_add (integrable_finset_sum _ (fun a _ => hint a))
    ((position_monomial_integrable hν hg he i j m 3).const_mul ε),
    integral_finset_sum _ (fun a _ => hint a),integral_const_mul ε] at h
  simp_rw [integral_const_mul] at h
  rw [show (Pi.single i (1:ℝ) : Conf) j=(Pi.single j (1:ℝ) : Conf) i by simp [Pi.single_apply,eq_comm] ]
  exact h.symm


end
end SlabHeat3D
