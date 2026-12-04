import SlabHeat3D.LagFrame
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ

theorem mass_polarization {α : Type*} [Fintype α] (v w : α → ℝ) :
    (legMass (v+w)-legMass v-legMass w)/2=v ⬝ᵥ w := by
  unfold legMass dotProduct
  simp only [Pi.add_apply,←Finset.sum_sub_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  ring

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

theorem dual_mass_derivative (v : J → ℝ) (t : ℝ) :
    HasDerivAt (fun r => legMass (oneCoefficientFlow U r v))
      (-2*legMass (readPorts (oneCoefficientFlow U t v))) t := by
  apply (leg_mass_derivative (one_coefficient_flow_derivative U v t)).congr_deriv
  rw [dotProduct_mulVec,vecMul_transpose,dotProduct_comm,energy_drift_matrix_action,
    physical_hartree_drift_dissipation hν hg hε hs,ports_mass]
  ring

theorem dual_pair_derivative (v w : J → ℝ) (t : ℝ) :
    HasDerivAt (fun r => oneCoefficientFlow U r v ⬝ᵥ oneCoefficientFlow U r w)
      (-2*(readPorts (oneCoefficientFlow U t v) ⬝ᵥ readPorts (oneCoefficientFlow U t w))) t := by
  have d := (((dual_mass_derivative hν hg hε hs (v+w) t).sub
    (dual_mass_derivative hν hg hε hs v t)).sub (dual_mass_derivative hν hg hε hs w t)).div_const 2
  have add (a b : J → ℝ) : readPorts (a+b)=readPorts a+readPorts b := rfl
  simp only [map_add,add] at d
  simp_rw [←mass_polarization]
  apply d.congr_deriv
  ring

theorem dual_pair_balance (v w : J → ℝ) (s : ℝ) :
    v ⬝ᵥ w=oneCoefficientFlow U s v ⬝ᵥ oneCoefficientFlow U s w+
      2*(∫ r in (0:ℝ)..s, readPorts (oneCoefficientFlow U r v) ⬝ᵥ
        readPorts (oneCoefficientFlow U r w)) := by
  have c (z : J → ℝ) : Continuous (fun r => oneCoefficientFlow U r z) :=
    continuous_iff_continuousAt.mpr fun t => (one_coefficient_flow_derivative U z t).continuousAt
  have k : Continuous (fun r => -2*(readPorts (oneCoefficientFlow U r v) ⬝ᵥ
      readPorts (oneCoefficientFlow U r w))) := by
    unfold readPorts dotProduct
    fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => dual_pair_derivative hν hg hε hs v w t) (k.intervalIntegrable 0 s (μ := volume))
  have z (x : J → ℝ) : oneCoefficientFlow U 0 x=x := by simp [oneCoefficientFlow]
  rw [intervalIntegral.integral_const_mul,z,z] at e
  linarith only [e]


end
end SlabHeat3D
