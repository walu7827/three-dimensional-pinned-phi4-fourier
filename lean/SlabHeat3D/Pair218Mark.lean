import SlabHeat3D.Pair218Read
import SlabHeat3D.Near196Offset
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
local notation "Y" => ComplexSlots J (k+3)
local notation "Pm" => Equiv.Perm (Fin (k+3))
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
open scoped ContDiff Interval
local notation "V" => slabVolume n M

open Fin.CommRing
open private layer_sum197 from SlabHeat3D.Return197Discard

/-- The entire same-degree operator of R22 (194), before pairing. -/
def same218 (U : Mat) (d : ℕ) :
    ComplexSlots J (d+3) →L[ℝ] ComplexSlots J (d+3) :=
  (((3:ℂ) • ∑ e : LegPair (d+3),markMap196 U e).toContinuousLinearMap).restrictScalars ℝ

theorem same_eq218 (U : Mat) (y : Y) :
    same218 U k y=(3:ℂ) • selectedDrift U U⁻¹ y := by
  change (3:ℂ) • (∑ e : LegPair (k+3),markMap196 U e) y=_
  rw [LinearMap.sum_apply]
  congr 1
  funext v
  rw [Finset.sum_apply]
  rfl

private theorem zero_rows218 (U : Mat) (e : MarkLayout (k+3) (k+1))
    (c : Fin 2 → Bool) (y : Y) :
    offset193 (0,0,0) U 0 e c y=read193 (rows193 n M (0,0,0)) U 0 e c y := by
  funext v
  simp [offset193,wrapStep,show ((0:Fin (n+1)),(0:ZMod M),(0:ZMod M))=(0:I) from rfl]

theorem mark_size218 (σ : Pm) (e : LegPair (k+3)) (y : Y) {D : ℝ}
    (q : ∀ c,size193 (rows193 n M (0,0,0)) W 0 ((pairLayout e).trans σ.symm) c y≤D) :
    layerSize (markMap196 W e (permMap196 σ y))≤(1+1/ν)^2*2*D := by
  have b (u v : Bool) :
      cLength (sameSiteRead W⁻¹ e u v (y ∘ slotPerm σ))/Real.sqrt V≤D := by
    rw [←timed_read_zero,timed_read_perm,←same195,zero_rows218]
    exact q _
  rw [mul_assoc,two_mul]
  unfold layerSize
  refine (div_le_div_of_nonneg_right (two_leg_read_bound p zero_le_one a s e _) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_div_assoc,selected_site_identity p zero_le_one a s,
    show ∀ x y : ((Fin (k+1) → J) × I → ℂ),-x-y= -(x+y) by intros; abel]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [show ∀ x : ((Fin (k+1) → J) × I → ℂ),cLength (-x)=cLength x from fun x => by simp [cLength,cMass] ]
  refine (div_le_div_of_nonneg_right (coeff_add _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add (b true false) (b false true)

def sameCost218 (ν : ℝ) (k : ℕ) :=
  ‖(3:ℂ)‖*(∑ _ : LegPair (k+3), (1+1/ν)^2*2)

theorem same_bound218 (y : Y) {D : ℝ}
    (q : ∀ e : MarkLayout (k+3) (k+1),∀ c,size193 (rows193 n M (0,0,0)) W 0 e c y≤D) :
    layerSize (same218 W k y)≤sameCost218 ν k*D := by
  change layerSize ((3:ℂ) • (∑ e : LegPair (k+3),markMap196 W e) y)≤_
  rw [LinearMap.sum_apply,smul_layer_size,sameCost218,mul_assoc,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (layer_sum197 _ _).trans (sum_le_sum fun e _ => ?_)
  exact mark_size218 p a s (Equiv.refl _) e y (q _)

end
end SlabHeat3D.EulerSum
