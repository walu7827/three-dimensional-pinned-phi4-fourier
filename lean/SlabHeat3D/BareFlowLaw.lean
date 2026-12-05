import SlabHeat3D.BareGaussianLaw
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ
variable {ν : ℝ}
local notation "U" => bareRoot ν n M
local notation "Ph" => Phase n M
local notation "Z" => EuclideanSpace ℝ J
local notation "TG" => Function.HasTemperateGrowth
local notation "γ" => energyNormal J

open ProbabilityTheory

def bareFlowMap (ν t : ℝ) : Ph →L[ℝ] Ph :=
  (decodeEnergy 1).toContinuousLinearMap.comp
    ((shortProp (shortDrift (barePeriodic ν n M) 0) t).mulVecLin.toContinuousLinearMap.comp
      (encodePhase 1))

theorem bare_flow_apply (ν t : ℝ) (x : Ph) : bareFlowMap ν t x=bareState ν t x := by
  simp only [bareFlowMap,ContinuousLinearMap.comp_apply,encode_chart]
  rfl

theorem bare_state_zero (ν : ℝ) (x : Ph) : bareState ν 0 x=x := by
  rw [bareState,short_prop_zero,one_mulVec,decode_energy_chart _ _ (one_mul _)]

theorem bare_state_add (ν s t : ℝ) (x : Ph) :
    bareState ν s (bareState ν t x)=bareState ν (s+t) x := by
  simp only [bareState,chart_decode_energy _ _ (one_mul (1 : Matrix I I ℝ)),
    short_prop_action,linear_prop_add]

theorem bare_position_deriv (ν t : ℝ) (x : Ph) (i : I) :
    HasDerivAt (fun s => (bareState ν s x).1 i) ((bareState ν t x).2 i) t := by
  have d := hasDerivAt_pi.mp (short_prop_deriv (shortDrift (barePeriodic ν n M) 0)
    (energyChart 1 x) t) (.inl i)
  rw [short_drift_q] at d
  simpa only [bareState,decodeEnergy,LinearMap.coe_mk,AddHom.coe_mk,one_mulVec] using d

/-- Orthogonal transport on the standard energy law. -/
theorem bare_orthogonal_law (A : Matrix J J ℝ) (a : A*Aᵀ=1) :
    MeasurePreserving (toEuclideanLin A) γ γ := by
  have b := mul_eq_one_comm.mp a
  have inv (B C : Matrix J J ℝ) (h : B*C=1) (z : Z) :
      toEuclideanLin B (toEuclideanLin C z)=z := by
    change WithLp.toLp 2 (B *ᵥ (C *ᵥ z.ofLp))=z
    rw [mulVec_mulVec,h,one_mulVec,WithLp.toLp_ofLp]
  let e : Z ≃ₗ[ℝ] Z := LinearEquiv.ofLinear (toEuclideanLin A) (toEuclideanLin Aᵀ)
    (LinearMap.ext (inv _ _ a)) (LinearMap.ext (inv _ _ b))
  have p (x y : Z) : inner ℝ (e x) (e y)=inner ℝ x y := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    change (A *ᵥ y.ofLp) ⬝ᵥ (A *ᵥ x.ofLp)=_
    rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,b,one_mulVec]
  let u := e.isometryOfInner p
  refine ⟨(toEuclideanLin A).continuous_of_finiteDimensional.measurable,?_⟩
  rw [energyNormal,multivariateGaussian_zero_one]
  exact stdGaussian_map u

theorem bare_flow_law (hν : 0<ν) (t : ℝ) :
    MeasurePreserving (bareState (n:=n) (M:=M) ν t) (bareLaw ν) (bareLaw ν) := by
  have p := bare_orthogonal_law (bareRotation ν t) (bare_rotation_orthogonal (n:=n) (M:=M) hν t)
  have e : bareState ν t ∘ (bareSample ν : Z → Ph)=bareSample ν ∘ toEuclideanLin (bareRotation ν t) := by
    funext z
    rw [Function.comp_apply,←decode_energy_chart U U⁻¹ (bare_inverse_id hν).1
      (bareState ν t (bareSample ν z)),bare_rotation_chart hν]
    simp only [Function.comp_apply,bareSample,chart_decode_energy _ _ (bare_inverse_id hν).2.1]
    rfl
  have c : Continuous (bareState (n:=n) (M:=M) ν t) := by
    rw [←funext (bare_flow_apply (n:=n) (M:=M) ν t)]
    exact (bareFlowMap ν t).continuous
  refine ⟨c.measurable,?_⟩
  rw [bareLaw,Measure.map_map c.measurable (bare_sample_cont ν).measurable,e,
    ←Measure.map_map (bare_sample_cont ν).measurable p.measurable,p.map_eq]

end
end SlabHeat3D
