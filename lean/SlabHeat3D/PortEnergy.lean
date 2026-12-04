import SlabHeat3D.DelayedLoss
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

def readPorts (z : J → ℝ) (o : BathPort M) := z (.inr (heatSite o))

theorem ports_mass (z : J → ℝ) : legMass (readPorts z)=
    (∑ a : Face M, z (.inr (left a))^2)+∑ a : Face M, z (.inr (right a))^2 := by
  unfold legMass
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [readPorts,heatSite,add_comm]

theorem ports_continuous {z : ℝ → J → ℝ} (c : Continuous z) :
    Continuous (fun t => legMass (readPorts (z t))) := by
  unfold legMass readPorts
  fun_prop

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

theorem state_port_energy (v : J → ℝ) {r : ℝ} (hr : 0≤r) :
    let f := fun t => legMass (readPorts (oneStateFlow U (t+r) v))
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), f t)≤legMass v/2 := by
  have c : Continuous (fun t => oneStateFlow U t v) :=
    continuous_iff_continuousAt.mpr fun t => (one_state_flow_derivative U v t).continuousAt
  have d (t) : HasDerivAt (fun s => legMass (oneStateFlow U s v))
      (-2*legMass (readPorts (oneStateFlow U t v))) t := by
    apply (leg_mass_derivative (one_state_flow_derivative U v t)).congr_deriv
    rw [energy_drift_matrix_action,physical_hartree_drift_dissipation hν hg hε hs,ports_mass]
    ring
  have a := delayed_loss (ports_continuous c) (fun _ => leg_mass_nonneg _)
    (fun _ => leg_mass_nonneg _) d hr
  simpa only [oneStateFlow,zero_smul,NormedSpace.exp_zero,ContinuousLinearMap.one_apply] using a

theorem dual_port_energy (v : J → ℝ) {r : ℝ} (hr : 0≤r) :
    let f := fun t => legMass (readPorts (oneCoefficientFlow U (t+r) v))
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), f t)≤legMass v/2 := by
  have c : Continuous (fun t => oneCoefficientFlow U t v) :=
    continuous_iff_continuousAt.mpr fun t => (one_coefficient_flow_derivative U v t).continuousAt
  have d (t) : HasDerivAt (fun s => legMass (oneCoefficientFlow U s v))
      (-2*legMass (readPorts (oneCoefficientFlow U t v))) t := by
    apply (leg_mass_derivative (one_coefficient_flow_derivative U v t)).congr_deriv
    rw [dotProduct_mulVec,vecMul_transpose,dotProduct_comm,energy_drift_matrix_action,
      physical_hartree_drift_dissipation hν hg hε hs,ports_mass]
    ring
  have a := delayed_loss (ports_continuous c) (fun _ => leg_mass_nonneg _)
    (fun _ => leg_mass_nonneg _) d hr
  simpa only [oneCoefficientFlow,zero_smul,NormedSpace.exp_zero,ContinuousLinearMap.one_apply] using a

end
end SlabHeat3D
