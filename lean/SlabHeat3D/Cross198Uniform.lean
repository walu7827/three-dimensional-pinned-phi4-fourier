import SlabHeat3D.Cross198Layer
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "X" => ComplexSlots J 6

private def diagonal198 (n M : ℕ) :
    Site n M ↪ (Fin 3 → SlabCoord (Site n M)) where
  toFun i _ := .inl i
  inj' := fun _ _ h => Sum.inl.inj (congrFun h 0)

private theorem pack_mass198 (K : X) :
    (∑ a,∑ u,‖K (pack198 u a)‖^2)=cMass K := by
  rw [sum_comm,sum_slot_head]
  conv_lhs =>
    arg 2; ext x
    rw [sum_slot_head]
    arg 2; ext y
    rw [sum_slot_head]
    arg 2; ext z
    rw [Fintype.sum_unique]
  unfold cMass
  rw [sum_slot_head]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_slot_head]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_slot_head]
  rfl

/-- Restrict the threefold inverse chart to the diagonal rows. This
keeps the frequency bound for (198) independent of the volume. -/
theorem uniform_return198 (K : X) :
    layerSize (return197 (hartreeEnergyRoot n M p zero_le_one he hs) false (Equiv.refl _) K)≤
      (readingScale ν*(1+1/ν)^3)*layerSize K := by
  let B := hartreeEnergyRoot n M p zero_le_one he hs
  let t := triple197 B (Equiv.refl _) K
  have h (a : Fin 3 → J) : (∑ i,‖t a i‖^2)≤((1+1/ν)^3)^2*∑ u,‖K (pack198 u a)‖^2 := by
    have w := gram_restrict_bound _
      (tensor_array_bound _ (inverse_chart_bound (n:=n) (M:=M) p zero_le_one he hs) 3)
      (diagonal198 n M) (Function.Embedding.refl _) (fun u => K (pack198 u a))
    have e (i : I) (u : Fin 3 → J) :
        tensorEntry (chartEntry B⁻¹) (diagonal198 n M i) u=
          ∏ r,energyPositionRow B⁻¹ i (u r) := by
      refine prod_congr rfl fun r _ => ?_
      change chartEntry B⁻¹ (.inl i) (u r)=_
      cases u r <;> rfl
    unfold t
    simp_rw [triple_pack198,←e]
    exact w
  have m := sum_le_sum (s:=univ) (fun a _ => h a)
  rw [←mul_sum,pack_mass198] at m
  refine (sym_layer_size (send197 B false t)).trans ?_
  unfold layerSize
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have cp := reading_scale_pos ν
  apply (sq_le_sq₀ (coeff_nonneg _) (mul_nonneg (by positivity) (coeff_nonneg _))).mp
  rw [c_length_sq,mul_pow,mul_pow,c_length_sq,mul_assoc]
  exact (send_mass197 p he hs false t).trans (mul_le_mul_of_nonneg_left m (sq_nonneg _))

end
end SlabHeat3D.EulerSum
