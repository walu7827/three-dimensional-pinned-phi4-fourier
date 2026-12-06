import SlabHeat3D.TemperatureFlow
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped ContDiff
variable {T : ℝ≥0}
local notation "H" => Icc (0:ℝ) (T:ℝ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def extendRecord (X : C(H,E)) (s : ℝ) := X (projIcc 0 (T:ℝ) T.coe_nonneg s)

omit [NormedSpace ℝ E] in
theorem extend_record_cont (X : C(H,E)) : Continuous (extendRecord X) :=
  X.continuous.comp continuous_projIcc

omit [NormedSpace ℝ E] in
theorem extend_record_at (X : C(H,E)) (t : H) : extendRecord X t=X t := by
  simp [extendRecord,projIcc_of_mem _ t.property]

def primitiveLinear : C(H,E) →ₗ[ℝ] C(H,E) where
  toFun X := ⟨fun t => ∫ r in (0:ℝ)..(t:ℝ), extendRecord X r,
    (intervalIntegral.continuous_primitive
      (fun a b => (extend_record_cont X).intervalIntegrable a b) 0).comp continuous_subtype_val⟩
  map_add' X Y := by
    ext t
    exact intervalIntegral.integral_add ((extend_record_cont X).intervalIntegrable ..)
      ((extend_record_cont Y).intervalIntegrable ..)
  map_smul' a X := by
    ext t
    exact intervalIntegral.integral_smul a (extendRecord X)

theorem primitive_bound (X : C(H,E)) : ‖primitiveLinear X‖ ≤ (T:ℝ)*‖X‖ := by
  apply ((primitiveLinear X).norm_le (by positivity)).mpr
  intro t
  have b := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=(t:ℝ)) (f:=extendRecord X) (C:=‖X‖) (fun _ _ => X.norm_coe_le_norm _)
  rw [sub_zero,abs_of_nonneg t.property.1,mul_comm] at b
  exact b.trans (mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _))

def recordPrimitive : C(H,E) →L[ℝ] C(H,E) :=
  primitiveLinear.mkContinuous (T:ℝ) primitive_bound

theorem record_primitive_apply (X : C(H,E)) (t : H) :
    recordPrimitive X t=∫ r in (0:ℝ)..(t:ℝ), extendRecord X r := rfl

theorem record_integral_eq (X : C(H,E)) (f : ℝ → E) (h : ∀ t : H, X t=f t) (t : H) :
    recordPrimitive X t=∫ r in (0:ℝ)..(t:ℝ), f r := by
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le t.property.1] at hr
  let s : H := ⟨r,hr.1,hr.2.trans t.property.2⟩
  exact (extend_record_at X s).trans (h s)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem record_map_bound (L : E →L[ℝ] F) (X : C(H,E)) :
    ‖(⟨_,L.continuous.comp X.continuous⟩ : C(H,F))‖ ≤ ‖L‖*‖X‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (X.norm_coe_le_norm t) (norm_nonneg _))

def recordMap (L : E →L[ℝ] F) : C(H,E) →L[ℝ] C(H,F) :=
  LinearMap.mkContinuous
    { toFun := fun X => ⟨_,L.continuous.comp X.continuous⟩
      map_add' := fun X Y => ContinuousMap.ext (fun t => map_add L (X t) (Y t))
      map_smul' := fun a X => ContinuousMap.ext (fun t => map_smul L a (X t)) }
    ‖L‖ (record_map_bound L)


end
end SlabHeat3D
