import SlabHeat3D.CubicReturn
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

theorem kick_position_read (V : Matrix I I ℝ) (i : I) (v : Field n M) (t : ℝ) :
    positionFunctional V⁻¹ i (linearProp (slabLinear V) t (kickVector v))=
      ∑ j, v j*qpLeg V t i j := by
  rw [←kick_expand v]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold qpLeg hartreeState
  rw [kick_chart]
  rfl

theorem kick_momentum_read (V : Matrix I I ℝ) (i : I) (v : Field n M) (t : ℝ) :
    linearProp (slabLinear V) t (kickVector v) (.inr i)=∑ j, v j*ppLeg V t i j := by
  rw [←kick_expand v]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pp_state]
  rfl

theorem convolution_read (V : Matrix I I ℝ) (i : I) {f : ℝ → Field n M} (hf : Continuous f)
    (t : ℝ) :
    let y := decodePhase V⁻¹ (linearConvolution (slabLinear V) (fun r => kickVector (f r)) t)
    y.1 i=(∫ r in (0:ℝ)..t, ∑ j, f r j*qpLeg V (t-r) i j) ∧
    y.2 i=(∫ r in (0:ℝ)..t, ∑ j, f r j*ppLeg V (t-r) i j) := by
  let g := fun r => linearProp (slabLinear V) (t-r) (kickVector (f r))
  have c : Continuous g := ((linear_prop_continuous _).comp
    (continuous_const.sub continuous_id)).clm_apply (kick_vector_continuous.comp hf)
  let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ) (Sum.inr i)
  constructor
  · change positionFunctional V⁻¹ i (∫ r in (0:ℝ)..t, g r)=_
    rw [←(positionFunctional V⁻¹ i).intervalIntegral_comp_comm (c.intervalIntegrable 0 t)]
    exact intervalIntegral.integral_congr fun r _ => kick_position_read V i (f r) (t-r)
  change L (∫ r in (0:ℝ)..t, g r)=_
  rw [←L.intervalIntegral_comp_comm (c.intervalIntegrable 0 t)]
  exact intervalIntegral.integral_congr fun r _ => kick_momentum_read V i (f r) (t-r)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H₀" => physicalHartree n M hν hg he hs

local notation "C₀" => hartreeProfile n M hν hg he hs

theorem native_return (z : PreparedSample n M) {t : ℝ} (ht : 0≤t) (i : I) :
    let X := microPath ν g ε 0 z
    let R := referencePath U z
    let f := fun r => cubicForce ε C₀ (X r)
    (X t).1 i=(R t).1 i+(∫ r in (0:ℝ)..t, ∑ j, f r j*qpLeg U (t-r) i j) ∧
    (X t).2 i=(R t).2 i+(∫ r in (0:ℝ)..t, ∑ j, f r j*ppLeg U (t-r) i j) := by
  have c := (cubic_force_continuous ε C₀).comp (actual_path_continuous hν hg he z)
  obtain ⟨a,b⟩ := convolution_read U i c t
  dsimp only
  rw [actual_duhamel hν hg he hs z ht]
  exact ⟨congrArg ((referencePath U z t).1 i+·) a,
    congrArg ((referencePath U z t).2 i+·) b⟩


end
end SlabHeat3D
