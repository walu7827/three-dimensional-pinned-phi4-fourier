import SlabHeat3D.EnergyResponse
import SlabHeat3D.TerminalNoise
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
variable {t : ℝ}

def freeEnergyLeg (V : Mat) (t : ℝ) (a : J) (x : Ph) :=
  oneCoefficientFlow V t (Pi.single a 1) ⬝ᵥ energyChart V x

def noiseEnergyLeg (V : Mat) (t : ℝ) (a : J) :=
  terminalNoise (energyResponse V t a)

theorem response_convolution (V : Mat) (w : BathSample M) (t : ℝ) (a : J) :
    (∫ r in (0:ℝ)..t,slabLinear V (linearProp (slabLinear V) (t-r) (energyInput V w r))) a=
      √2*∑ o,pathPort o (energyResponse V t a o).p t w := by
  have c : Continuous (fun r => slabLinear V (linearProp (slabLinear V) (t-r) (energyInput V w r))) :=
    (slabLinear V).continuous.comp
      (((linear_prop_continuous (slabLinear V)).comp
        (continuous_const.sub continuous_id)).clm_apply (energy_input_continuous V w))
  let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ) a
  have e (r : ℝ) : L (slabLinear V (linearProp (slabLinear V) (t-r) (energyInput V w r)))=
      √2*∑ o,(energyResponse V t a o).p r*portValue o r w := by
    rw [energy_input_sum]
    simp only [map_smul,map_sum,smul_eq_mul]
    exact congrArg (fun z : ℝ => √2*z) (sum_congr rfl fun _ _ => mul_comm _ _)
  have d (o : BathPort M) : Continuous (fun r => (energyResponse V t a o).p r*portValue o r w) :=
    (energyResponse V t a o).cont.mul (port_value_continuous o w)
  change L (∫ r in (0:ℝ)..t,slabLinear V (linearProp (slabLinear V) (t-r) (energyInput V w r)))=_
  rw [←L.intervalIntegral_comp_comm (c.intervalIntegrable 0 t)]
  simp_rw [e,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finset_sum (fun o _ => (d o).intervalIntegrable _ _)]
  rfl

/-- On one bath event, simultaneously for every initial state, time
and energy coordinate, including the direct momentum noise. -/
theorem reference_energy_path :
    ∀ᵐ w ∂bathLaw M,∀ (x : Ph) (t : ℝ) (a : J),
      energyChart U (referencePath U (x,w) t) a=freeEnergyLeg U t a x+noiseEnergyLeg U t a w := by
  filter_upwards [port_zero_ae] with w hw
  intro x t a
  have z := energy_input_zero U hw
  rw [←encode_chart,referencePath,encode_decode hν hg he hs,
    forced_convolution _ _ _ (energy_input_continuous U w)]
  simp only [z,sub_zero,Pi.add_apply,response_convolution,state_coordinate,encode_chart,
    freeEnergyLeg,noiseEnergyLeg,terminalNoise,TerminalResponse.sample,response_end,sum_add_distrib]
  rw [energy_input_sum,Pi.smul_apply,sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,mul_comm (portValue _ _ _)]
  ring

end
end SlabHeat3D
