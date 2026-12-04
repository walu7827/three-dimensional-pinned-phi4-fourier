import SlabHeat3D.StaticNormalization
import SlabHeat3D.StaticDerivative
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
local notation "J₀" => Set.Icc (0:ℝ) 1
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ J₀)
local notation "w" => staticWeight ν g ε c
local notation "Z" => staticMass ν g ε c
local notation "μ" => staticLaw ν g ε c

include hν hg he hc hh
theorem static_quotient_deriv {f : Ph → ℝ} (hf : TG f) :
    HasDerivWithinAt (fun t => ∫ x,f x ∂μ t)
      ((∫ x,tiltEnergy ε c x.1*f x ∂μ h)-
       (∫ x : Ph,tiltEnergy ε c x.1 ∂μ h)*(∫ x,f x ∂μ h)) J₀ h := by
  have hp := static_mass_pos hν hg he c hc hh
  have dz : HasDerivWithinAt (Z) (∫ x,w h x*tiltEnergy ε c x.1) J₀ h := by
    simpa only [mul_one,staticMass] using static_integral_deriv hν hg he c hc hh
      (Function.HasTemperateGrowth.const (1:ℝ))
  have b := (static_integral_deriv hν hg he c hc hh hf).div dz hp.ne'
  apply HasDerivWithinAt.congr _ (fun t ht => static_expectation hν hg he c hc ht f)
    (static_expectation hν hg he c hc hh f)
  apply b.congr_deriv
  rw [static_expectation hν hg he c hc hh,static_expectation hν hg he c hc hh,
    static_expectation hν hg he c hc hh]
  field_simp

theorem static_tilt_sum {f : Ph → ℝ} (hf : TG f) :
    (∫ x,tiltEnergy ε c x.1*f x ∂μ h)= -ε*∑ i,(∫ x,quarticInsertion c i x*f x ∂μ h) := by
  have u (i) : Integrable (fun x => w h x*(quarticInsertion c i x*f x)) :=
    static_weight_integrable hν hg he c hc hh ((insertion_growth c i).mul hf)
  have e (x : Ph) : w h x*(tiltEnergy ε c x.1*f x)=
      -ε*∑ i,w h x*(quarticInsertion c i x*f x) := by
    rw [tilt_as_insertions,mul_assoc (-ε),Finset.sum_mul,mul_left_comm (w h x),Finset.mul_sum (a:=w h x)]
  simp_rw [static_expectation hν hg he c hc hh,e]
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => u i),←Finset.sum_div]
  ring

theorem static_observable_deriv {f : Ph → ℝ} (hf : TG f) :
    HasDerivWithinAt (fun t => ∫ x,f x ∂μ t)
      (-ε*∑ i,((∫ x,quarticInsertion c i x*f x ∂μ h)-
        (∫ x,quarticInsertion c i x ∂μ h)*(∫ x,f x ∂μ h))) J₀ h := by
  have a := static_tilt_sum hν hg he c hc hh (Function.HasTemperateGrowth.const (1:ℝ))
  simp only [mul_one] at a
  apply (static_quotient_deriv hν hg he c hc hh hf).congr_deriv
  rw [static_tilt_sum hν hg he c hc hh hf,a,Finset.sum_sub_distrib,←Finset.sum_mul]
  ring


end
end SlabHeat3D
