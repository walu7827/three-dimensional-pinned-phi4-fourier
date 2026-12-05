import SlabHeat3D.TimeFields
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

/-- R13 h₀ with the time and dX normalizations of (116). -/
def timeFree (p : 0<ν) (ℓ B : ℝ) : ParityTimeSpace (ℓ*B) :=
  ((zero_collision_vector_mem p ℓ B).continuousLinearMap_comp slabParity.orthogonalProjection).toLp _

theorem time_free_ae (p : 0<ν) (hl : 0<ℓ) (B : ℝ) :
    (fun t => (timeFree p ℓ B t : H)) =ᵐ[W(ℓ*B)] zeroCollisionVector ν ℓ := by
  filter_upwards [((zero_collision_vector_mem p ℓ B).continuousLinearMap_comp
    slabParity.orthogonalProjection).coeFn_toLp] with t e
  exact (congrArg (fun z : slabParity => (z : H)) e).trans (project_zero_collision p hl t)

/-- Identify the already verified left vector of (116) with the full operator
acting on exactly the response used in (117). -/
theorem weak_vector_volterra (p : 0<ν) (hl : 0<ℓ) (B : ℝ)
    {y : ℝ → H} (c : ContinuousOn y (Ici 0)) :
    parityWeakVector p ℓ B c =
      (1+timeVolterra p ℓ (ℓ*B) false) (parityTimeResponse (ℓ*B) c)-timeFree p ℓ B := by
  let f := parityTimeResponse (ℓ*B) c
  let g := timeVolterra p ℓ (ℓ*B) false f
  have e : (fun t => (f t : H)) =ᵐ[W(ℓ*B)] slabParity.starProjection ∘ y := by
    filter_upwards [parity_time_response_ae (ℓ*B) c] with t a
    exact congrArg (fun z : slabParity => (z : H)) a
  change parityWeakVector p ℓ B c=f+g-timeFree p ℓ B
  apply Lp.ext
  filter_upwards [parity_weak_ae p hl B c,e,time_volterra_forward p hl f e,time_free_ae p hl B,
    Lp.coeFn_add f g,Lp.coeFn_sub (f+g) (timeFree p ℓ B)] with t a b d k u v
  apply Subtype.ext
  rw [v,Pi.sub_apply,u,Pi.add_apply,Submodule.coe_sub,Submodule.coe_add,a,b,k]
  exact congrArg (fun z : H => slabParity.starProjection (y t)+z-zeroCollisionVector ν ℓ t) d.symm

end
end SlabHeat3D
