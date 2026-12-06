import SlabHeat3D.EquilibriumPorts
import SlabHeat3D.ReferenceDensity
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H₀" => physicalHartree n M hν hg he hs

theorem input_projection (w : BathSample M) (i : I) (t r : ℝ) :
    positionFunctional U⁻¹ i (slabLinear U (linearProp (slabLinear U) (t-r) (energyInput U w r)))=
      √2 * ∑ o : BathPort M, ppLeg U (t-r) i (heatSite o)*portValue o r w := by
  rw [energy_input_sum]
  simp only [map_smul,map_sum,smul_eq_mul,port_response hν hg he hs]
  exact congrArg (fun x : ℝ => √2*x) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem convolution_projection (w : BathSample M) (i : I) (t : ℝ) :
    positionFunctional U⁻¹ i
      (∫ r in (0:ℝ)..t, slabLinear U (linearProp (slabLinear U) (t-r) (energyInput U w r)))=
      drivenPosition U i t w := by
  have c : Continuous (fun r => slabLinear U (linearProp (slabLinear U) (t-r) (energyInput U w r))) :=
    (slabLinear U).continuous.comp
    (((linear_prop_continuous (slabLinear U)).comp
      (continuous_const (y:=t) |>.sub continuous_id)).clm_apply (energy_input_continuous U w))
  have d (o : BathPort M) : Continuous (fun r => ppLeg U (t-r) i (heatSite o)*portValue o r w) :=
    ((pp_continuous U i (heatSite o)).comp (continuous_const.sub continuous_id)).mul
      (port_value_continuous o w)
  rw [←(positionFunctional U⁻¹ i).intervalIntegral_comp_comm (c.intervalIntegrable 0 t)]
  simp_rw [input_projection hν hg he hs,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finset_sum (fun o _ => (d o).intervalIntegrable _ _)]
  rfl

/-- One sample condition suffices simultaneously at every time. -/
theorem reference_projection (w : DriveSample n M) (h : ∀ o, portValue o 0 w.2=0) (t : ℝ) (i : I) :
    (referencePath U (physicalSample U w) t).1 i=driveField U w (t,i) := by
  change positionFunctional U⁻¹ i (forcedState (slabLinear U)
    (encodePhase U (decodePhase U⁻¹ (fun j => w.1 j))) (energyInput U w.2) t)=_
  rw [encode_decode hν hg he hs,forced_convolution _ _ _ (energy_input_continuous U w.2),
    map_add,map_add,map_sub,position_input_zero,position_input_zero,sub_self,add_zero,
    free_position U i w.1]
  have z := energy_input_zero U h
  simp only [z,sub_zero,convolution_projection hν hg he hs]
  rfl

theorem reference_projection_ae :
    ∀ᵐ w ∂driveLaw n M, ∀ t i,
      (referencePath U (physicalSample U w) t).1 i=driveField U w (t,i) := by
  have m : MeasurePreserving Prod.snd (driveLaw n M) (bathLaw M) := measurePreserving_snd
  exact (m.quasiMeasurePreserving.ae port_zero_ae).mono fun w h =>
    reference_projection hν hg he hs w h


end
end SlabHeat3D
