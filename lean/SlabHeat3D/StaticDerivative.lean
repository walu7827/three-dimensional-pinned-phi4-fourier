import SlabHeat3D.StaticInterpolation
import SlabHeat3D.ClosedIntervalIntegral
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

theorem static_point_deriv (ν g ε : ℝ) (x : Ph) (t a : ℝ) :
    HasDerivAt (fun r => staticWeight ν g ε c r x*a)
      (staticWeight ν g ε c t x*(tiltEnergy ε c x.1*a)) t := by
  unfold staticWeight
  apply (((((hasDerivAt_id' t).sub_const 1).mul_const (tiltEnergy ε c x.1)).const_add
    (-hamiltonian ν g ε x.1 x.2)).exp.mul_const a).congr_deriv
  ring

include hν hg he hc hh in
theorem static_integral_deriv {f : Ph → ℝ} (hf : TG f) :
    HasDerivWithinAt (fun t => ∫ x,w t x*f x)
      (∫ x,w h x*(tiltEnergy ε c x.1*f x)) J₀ h := by
  let B := fun x : Ph => weight ν g 0 x.1 x.2*(tiltEnergy ε c x.1*f x)
  have hi : Integrable B :=
    (physical_temperate_integrable hν hg (le_refl (0:ℝ)) ((tilt_growth ε c).mul hf)).2
  apply closed_interval_integral_deriv (fun t x => w t x*f x)
    (fun t x => w t x*(tiltEnergy ε c x.1*f x)) (fun x => ‖B x‖)
    (fun _ ht => static_weight_integrable hν hg he c hc ht hf) hi.norm
    (fun x t _ => (static_point_deriv c ν g ε x t _).hasDerivWithinAt) _ hh
  intro x t ht
  dsimp only [B]
  rw [norm_mul,norm_mul (weight _ _ _ _ _),Real.norm_of_nonneg
    (show 0≤w t x from (Real.exp_pos _).le),Real.norm_of_nonneg
    (show 0≤weight ν g 0 x.1 x.2 from (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (static_weight_domination he ν g c hc ht x) (norm_nonneg _)


end
end SlabHeat3D
