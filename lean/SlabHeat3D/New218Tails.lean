import SlabHeat3D.New218Maps
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "X" => ComplexSlots J (k+1)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
open scoped ContDiff Interval

variable {B D t : ℝ} {x v : ℝ → ComplexSlots (SlabCoord (Site n M)) (k+1)}

theorem curve_cont218 (h : Curve218 B D x v) : Continuous x :=
  continuous_iff_continuousAt.mpr fun r => (Curve218.dx h r).continuousAt

theorem curve_shift218 (h : Curve218 B D x v) (ht : 0≤t) :
    Curve218 B D (fun r => x (r-t/n)) (fun r => v (r-t/n)) := by
  refine ⟨(Curve218.cv h).comp (show Continuous (fun r : ℝ => r-t/n) by fun_prop),fun r => ?_,fun r hr =>
    h.bound _ ((sub_le_self _ (div_nonneg ht (Nat.cast_nonneg _))).trans hr)⟩
  simpa using (h.dx (r-t/n)).scomp r ((hasDerivAt_id' r).sub_const (t/(n:ℝ)))

def tailMap218 (U : Mat) (t : ℝ) (d : ℕ) :
    ComplexSlots J (d+1) →L[ℝ] (I → ComplexSlots J d) :=
  let slice : ComplexSlots J (d+1) →ₗ[ℝ] (I → ComplexSlots J d) :=
    { toFun := complexMomentumSlice
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  ContinuousLinearMap.pi fun i => (tensorMap218 (propMatrix192 U t) d).comp
    ((ContinuousLinearMap.proj i).comp (slice.toContinuousLinearMap.comp (symMap215.restrictScalars ℝ)))

theorem tail_bound218 (ht : 0≤t) (y : X) :
    tailSize213 (tailMap218 W t k y)≤layerSize y := by
  refine le_trans ?_ (sym_layer_size y)
  apply (sq_le_sq₀ (stack_pos194 _) (layer_size_nonneg _)).mp
  rw [stack_layer194,layerSize,div_pow,c_length_sq,Real.sq_sqrt slab_volume_pos.le]
  exact div_le_div_of_nonneg_right ((sum_le_sum fun i _ =>
    propagate_contract p zero_le_one a s ht (complexMomentumSlice (symSlots y) i)).trans
    (slice_mass_le _)) slab_volume_pos.le

/-- The stacked old slots and their actual velocity meet precisely
the common-site square bounds required by the second part of (213). -/
theorem tails_bound218 (hb : 0≤B) (ht : 0≤t) (h : Curve218 B D x v) :
    tails213 B (B*D^2) (tailMap218 W t k ∘ x) (tailMap218 W t k ∘ v) := by
  let L := tailMap218 W t k
  have c : Continuous (L ∘ v) := L.continuous.comp (Curve218.cv h)
  have b (y : ℝ → X) (q : ∀ r,r≤B → layerSize (y r)≤D) :
      (∫ r in (0:ℝ)..B,tailSize213 (L (y r))^2)≤B*D^2 := by
    rw [intervalIntegral.integral_of_le hb]
    have eq : (∫ _ in Ioc (0:ℝ) B,D^2)=B*D^2 := by
      rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hb,smul_eq_mul]
    rw [←eq]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact pow_le_pow_left₀ (stack_pos194 _) ((tail_bound218 p a s ht _).trans (q r hr.2)) 2
  refine ⟨⟨(L.continuous.comp (curve_cont218 h)).continuousOn,segment_l2 hb c.continuousOn,?_⟩,
    b x (fun r hr => (h.bound r hr).1),b v (fun r hr => (h.bound r hr).2)⟩
  intro u w _ _ _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => L.hasFDerivAt.comp_hasDerivAt r (h.dx r)) (c.intervalIntegrable u w)

end
end SlabHeat3D.EulerSum
