import SlabHeat3D.Triple218Window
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
local notation "G" => Matrix J J ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "Y" => ComplexSlots J (k+3)

open private ordered218 from SlabHeat3D.Old218Piece
open private major218 from SlabHeat3D.Triple218Cut

theorem new_sub218 (B : Mat) (D : G) (x y : X) :
    newAction218 B D (x-y)=newAction218 B D x-newAction218 B D y := by
  have raw : rawRise B⁻¹ (symSlots (x-y))=rawRise B⁻¹ (symSlots x)-rawRise B⁻¹ (symSlots y) :=
    (ordered218 B k).map_sub x y
  have sub (u v : Y) : tensor214 D (u-v)=tensor214 D u-tensor214 D v := by
    funext z
    simp only [tensor214,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [newAction218,newAction218,newAction218,raw,sub,map_sub]

/-- The derivative bound is needed on the negative extension as well,
including when the shifted time crosses zero. -/
theorem shift_size218 {x v : ℝ → X} (dx : ∀ r,HasDerivAt x (v r) r)
    {B D r u : ℝ} (bound : ∀ s,s≤B → layerSize (v s)≤D) (hr : r≤B) (hp : 0≤u) :
    layerSize (x (r-u)-x r)≤D*u := by
  have h := (convex_Iic B).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (pack204.hasFDerivAt.comp_hasDerivAt s (dx s)).hasDerivWithinAt)
    (C:=D) (fun s hs => (pack_norm204 _).trans_le (bound s hs)) (show r ∈ Iic B from hr)
    (show r-u ∈ Iic B from (sub_le_self r hp).trans hr)
  rw [←pack_norm204,map_sub]
  simpa only [Function.comp_apply,sub_right_comm r u r,sub_self,zero_sub,norm_neg,
    Real.norm_of_nonneg hp] using h

theorem shift_integral218 (D : G) (B : Mat) {x : ℝ → X} (cx : Continuous x)
    {T r C : ℝ} (tp : 0≤T) (cp : 0≤C)
    (q : ∀ t ∈ Icc (0:ℝ) T,layerSize (newAction218 B (NormedSpace.exp (t • D))
      (x (r-t/n)-x r))≤C*markDecay t) :
    layerSize ((∫ t in Icc (0:ℝ) T,newAction218 B (NormedSpace.exp (t • D)) (x (r-t/n)))-
      (∫ t in Icc (0:ℝ) T,newAction218 B (NormedSpace.exp (t • D)) (x r)))≤C*13 := by
  have a := new_cont218 B D (x:=fun t => x (r-t/n)) (cx.comp (by fun_prop))
  have b := new_cont218 B D (x:=fun _ => x r) continuous_const
  have j : (∫ t in Ioc (0:ℝ) T,markDecay t)≤13 := by
    rw [←integral_Icc_eq_integral_Ioc]
    exact mark_decay_integral tp
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←integral_sub a.integrableOn_Ioc b.integrableOn_Ioc]
  refine (major218 le_rfl (a.sub b) (C:=C) ?_).trans (mul_le_mul_of_nonneg_left j cp)
  intro t ht
  simpa only [new_sub218] using q t ⟨ht.1.le,ht.2⟩

end
end SlabHeat3D.EulerSum
