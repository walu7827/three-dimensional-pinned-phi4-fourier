import SlabHeat3D.RecordPrimitive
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def recordAction (A : C(H,E →L[ℝ] E)) (X : C(H,E)) : C(H,E) :=
  ⟨_,A.continuous.clm_apply X.continuous⟩

theorem primitive_zero (X V : C(H,E)) (h : X=recordPrimitive V) {K : ℝ}
    (b : ∀ t : H, ‖V t‖ ≤ K*‖X t‖) : X=0 := by
  let f := fun t : ℝ => ∫ r in (0:ℝ)..t, extendRecord V r
  have e (t : H) : f t=X t := by rw [h]; rfl
  have d (t : ℝ) : HasDerivAt f (extendRecord V t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((extend_record_cont V).intervalIntegrable 0 t)
      (extend_record_cont V).stronglyMeasurable.stronglyMeasurableAtFilter
      (extend_record_cont V).continuousAt
  have q := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (a:=0) (b:=(T:ℝ)) (K:=K) (continuous_iff_continuousAt.mpr
      (fun t => (d t).continuousAt)).continuousOn
    (fun t _ => (d t).hasDerivWithinAt) (by simp [f]) (by
      intro t ht
      let s : H := ⟨t,ht.1,ht.2.le⟩
      change ‖extendRecord V s‖≤K*‖f s‖
      rw [extend_record_at,e]
      exact b s)
  exact ContinuousMap.ext (fun t => (e t).symm.trans (q t t.property))

theorem record_linear_unique (A : C(H,E →L[ℝ] E)) {X Y : C(H,E)}
    (h : X-recordPrimitive (recordAction A X)=Y-recordPrimitive (recordAction A Y)) : X=Y := by
  apply sub_eq_zero.mp
  apply primitive_zero _ (recordAction A X-recordAction A Y) (by
    rw [map_sub]
    calc
      _ = (X-recordPrimitive (recordAction A X))-(Y-recordPrimitive (recordAction A Y)) +
          (recordPrimitive (recordAction A X)-recordPrimitive (recordAction A Y)) := by abel
      _ = _ := by rw [h,sub_self,zero_add])
    (K:=‖A‖)
  intro t
  change ‖A t (X t)-A t (Y t)‖≤‖A‖*‖(X-Y) t‖
  rw [←map_sub]
  exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm t) (norm_nonneg _))

variable [FiniteDimensional ℝ E]

theorem record_linear_solve (A : C(H,E →L[ℝ] E)) (W : C(H,E)) {K : ℝ} (hk : 0<K)
    (ha : ∀ t : H, ‖A t‖≤K) :
    ∃ X : C(H,E), X-recordPrimitive (recordAction A X)=W ∧
      ∀ t : H, ‖X t‖≤‖W‖*Real.exp (K*t) := by
  obtain ⟨y,c,h,b⟩ := linear_record_variation T.coe_nonneg
    (extendRecord A) (extend_record_cont A) (extendRecord W) (extend_record_cont W)
    hk (norm_nonneg W) (fun _ _ => ha _) (fun _ _ => W.norm_coe_le_norm _)
  let X : C(H,E) := ⟨_,continuousOn_iff_continuous_restrict.mp c⟩
  refine ⟨X,ContinuousMap.ext (fun t => ?_),fun t => b t t.property⟩
  have e := record_integral_eq (recordAction A X) (fun r => extendRecord A r (y r))
    (fun s => by dsimp only; rw [extend_record_at]; rfl) t
  change y t-recordPrimitive (recordAction A X) t=W t
  rw [e,h t t.property,extend_record_at,add_sub_cancel_right]

theorem record_linear_bound (A : C(H,E →L[ℝ] E)) {X W : C(H,E)} {K : ℝ} (hk : 0<K)
    (ha : ∀ t : H, ‖A t‖≤K) (hx : X-recordPrimitive (recordAction A X)=W) :
    ‖X‖≤‖W‖*Real.exp (K*T) := by
  obtain ⟨Y,e,b⟩ := record_linear_solve A W hk ha
  rw [record_linear_unique A (hx.trans e.symm)]
  exact (Y.norm_le (by positivity)).mpr fun t =>
    (b t).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hk.le)) (norm_nonneg _))


end
end SlabHeat3D
