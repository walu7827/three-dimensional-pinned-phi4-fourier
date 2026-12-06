import SlabHeat3D.TerminalGaussian
import SlabHeat3D.ReferenceProjection
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {t : ℝ}

def energyResponse (V : Mat) (t : ℝ) (a : J) (o : BathPort M) : TerminalResponse t where
  q := fun r => linearProp (slabLinear V) (t-r) (portImpulse o) a
  p := fun r => slabLinear V (linearProp (slabLinear V) (t-r) (portImpulse o)) a
  deriv := by
    intro r
    have d := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ) a).hasFDerivAt.comp_hasDerivAt
      (t-r) (one_state_flow_derivative V (portImpulse o) (t-r))
    have h : HasDerivAt (fun s : ℝ => t-s) (-1) r := by simpa using (hasDerivAt_id' r).const_sub t
    simpa only [Function.comp_def,mul_neg_one] using d.comp r h
  cont := (continuous_apply a).comp ((slabLinear V).continuous.comp
    (((linear_prop_continuous (slabLinear V)).comp
      (continuous_const.sub continuous_id)).clm_apply continuous_const))

omit [NeZero M] in
theorem port_impulse_single (o : BathPort M) :
    portImpulse (n:=n) o=Pi.single (.inr (heatSite o)) 1 := by
  funext j
  cases j <;> simp [portImpulse,kickVector,Pi.single_apply]

theorem state_coordinate (V : Mat) (t : ℝ) (a : J) (z : J → ℝ) :
    linearProp (slabLinear V) t z a=oneCoefficientFlow V t (Pi.single a 1) ⬝ᵥ z := by
  rw [coefficient_state_flow_duality,single_dotProduct,one_mul]
  rfl

theorem response_port (V : Mat) (t : ℝ) (a : J) (o : BathPort M) (r : ℝ) :
    (energyResponse V t a o).q r=readPorts (oneCoefficientFlow V (t-r) (Pi.single a 1)) o := by
  change linearProp _ _ (portImpulse o) a=_
  rw [state_coordinate,port_impulse_single,dotProduct_single,mul_one]
  rfl

theorem response_end (V : Mat) (t : ℝ) (a : J) (o : BathPort M) :
    (energyResponse V t a o).q t=portImpulse o a := by
  change linearProp (slabLinear V) (t-t) (portImpulse o) a=_
  rw [sub_self,linear_prop_zero]

end
end SlabHeat3D
