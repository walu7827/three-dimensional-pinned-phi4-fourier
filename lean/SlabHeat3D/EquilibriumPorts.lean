import SlabHeat3D.ReferenceRecord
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

def portImpulse (o : BathPort M) : J → ℝ :=
  kickVector (Pi.single (heatSite o) 1)

theorem encode_chart (V : Matrix I I ℝ) (x : Phase n M) : encodePhase V x=energyChart V x := by
  funext j
  cases j <;> rfl

theorem energy_input_sum (V : Matrix I I ℝ) (w : BathSample M) (t : ℝ) :
    energyInput V w t=√2 • ∑ o : BathPort M, portValue o t w • portImpulse (n:=n) o := by
  rw [energyInput,encode_chart,equilibriumInput]
  funext j
  cases j with
  | inl i =>
    simp [energyChart,bathKick,Pi.smul_apply,Finset.sum_apply,portImpulse,kickVector]
  | inr i =>
    obtain ⟨a,b⟩ := i
    rw [Pi.smul_apply,Finset.sum_apply]
    change (if a=0 then √(2*(1+0/2))*portValue (false,b) t w else 0)+
      (if a=Fin.last n then √(2*(1-0/2))*portValue (true,b) t w else 0)=
      √2*(∑ o : BathPort M, portValue o t w*(Pi.single (heatSite o) 1 : I → ℝ) (a,b))
    have f (d : Fin (n+1)) (v : Face M → ℝ) :
        (∑ c, v c*(Pi.single (d,c) 1 : I → ℝ) (a,b))=if a=d then v b else 0 := by
      by_cases h : a=d <;> simp [Pi.single_apply,h]
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    change _=√2*((∑ c, portValue (true,c) t w*(Pi.single (Fin.last n,c) 1 : I → ℝ) (a,b))+
      ∑ c, portValue (false,c) t w*(Pi.single (0,c) 1 : I → ℝ) (a,b))
    rw [f _ (fun c => portValue (true,c) t w),f _ (fun c => portValue (false,c) t w)]
    simp only [zero_div,add_zero,sub_zero,mul_one,mul_add,mul_ite,mul_zero]
    exact add_comm _ _

theorem port_zero_ae : ∀ᵐ w ∂bathLaw M, ∀ o, portValue o 0 w=0 := by
  apply ae_all_iff.mpr
  intro o
  simpa only [portValue,Real.toNNReal_zero] using
    ((bathPath_isBrownian o).toIsPreBrownian.hasLaw_eval 0).ae_eq_const_of_gaussianReal

theorem energy_input_zero (V : Matrix I I ℝ) {w : BathSample M}
    (h : ∀ o, portValue o 0 w=0) : energyInput V w 0=0 := by
  rw [energy_input_sum]
  simp [h]

def positionFunctional (A : Matrix I I ℝ) (i : I) : (J → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (Field n M) (Field n M)).comp (decodePhase A))

theorem position_input_zero (V : Matrix I I ℝ) (i : I) (w : BathSample M) (t : ℝ) :
    positionFunctional V⁻¹ i (energyInput V w t)=0 := by
  rw [energyInput,encode_chart]
  change (decodePhase V⁻¹ (energyChart V (0,(equilibriumInput (n:=n) w t).2))).1 i=0
  rw [kick_chart,decode_kick]
  rfl

theorem free_position (V : Matrix I I ℝ) (i : I) (x : EuclideanSpace ℝ J) (t : ℝ) :
    positionFunctional V⁻¹ i (linearProp (slabLinear V) t (fun j => x j))=
      energyRead (initialReading V t i) x := by
  change (decodePhase V⁻¹ (oneStateFlow V t (fun j => x j))).1 i=_
  rw [decoded_position,←coefficient_state_flow_duality]
  rfl

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H₀" => physicalHartree n M hν hg he hs

theorem port_response (i : I) (o : BathPort M) (t : ℝ) :
    positionFunctional U⁻¹ i (slabLinear U (linearProp (slabLinear U) t (portImpulse o)))=
      ppLeg U t i (heatSite o) := by
  change (decodePhase U⁻¹ (slabLinear U (oneStateFlow U t (portImpulse o)))).1 i=_
  rw [decode_drift hν hg he hs,pp_state]
  rfl


end
end SlabHeat3D
