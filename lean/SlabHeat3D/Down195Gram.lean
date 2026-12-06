import SlabHeat3D.Down195Sign
import SlabHeat3D.Down195Pairs
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "S" => symmetricTensors J (k+1)
local notation "T" => symmetricTensors J (k+3)

variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p hg he hs
local notation "L" => (1+1/ν)^2
local notation "d₀" => returnCost ν k
local notation "b₀" => ((k+3:ℕ):ℝ)^2*L

variable {O : symmetricTensors (SlabCoord (Site n M)) (k+1) →ₗ[ℂ] (Phase n M → ℂ)}
    {E : symmetricTensors (SlabCoord (Site n M)) (k+1) ≃ₗ[ℂ]
      symmetricTensors (SlabCoord (Site n M)) (k+1)}
    {Q : symmetricTensors (SlabCoord (Site n M)) (k+1) →ₗ[ℂ]
      symmetricTensors (SlabCoord (Site n M)) (k+1)}
    {P : symmetricTensors (SlabCoord (Site n M)) (k+3) →ₗ[ℂ] (Phase n M → ℂ)}
    {F : symmetricTensors (SlabCoord (Site n M)) (k+3) ≃ₗ[ℂ]
      symmetricTensors (SlabCoord (Site n M)) (k+3)}
    {W : symmetricTensors (SlabCoord (Site n M)) (k+3) →ₗ[ℂ]
      symmetricTensors (SlabCoord (Site n M)) (k+3)} {r : ℝ}

theorem upper195 (hi : DiagonalGradeEstimate U ν g ε r P F W) (K : T) :
    layerSize ((F (reverseTensor K)).val-(reverseTensor K).val)≤
      ε^2*r*layerSize K.val+3*ε*(b₀*pairAtZero U⁻¹ K.val) := by
  let Y := reverseTensor K
  let a := (F Y).val-Y.val
  let b := (3*(ε:ℂ)) • allPairs U⁻¹ Y.val
  have h := coeff_sub (a+b) b
  rw [add_sub_cancel_right] at h
  have t := h.trans (add_le_add (hi.taylor Y) (le_refl _))
  unfold Y b at t
  rw [reverse_length,coeff_smul,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg he] at t
  refine (div_le_div_of_nonneg_right t (Real.sqrt_nonneg _)).trans ?_
  rw [add_div,mul_div_assoc,mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (reverse_pairs195 p hg he hs K)
    (by positivity))

/-- Apply the lower Gram before taking the difference, exactly as
in the true adjoint formula of R20. -/
theorem both195 (lo : DiagonalGradeEstimate U ν g ε r O E Q)
    (hi : DiagonalGradeEstimate U ν g ε r P F W) (hr : 0≤r) (K : T) :
    layerSize ((trueReturn U⁻¹ ε E F K).val-(ε:ℂ) • (leadingReturn U⁻¹ K).val)≤
      2*ε*(d₀*L*(ε^2*r*layerSize K.val+3*ε*(b₀*pairAtZero U⁻¹ K.val))+
        ε*r*(d₀*pairAtZero U⁻¹ K.val)) := by
  let Z := leadingReturn U⁻¹ K
  let Y := reverseTensor K
  let H := reverseTensor (weightedReturn U⁻¹ (F Y-Y))
  have dp := return_cost_nonneg k p
  have x : layerSize H.val≤d₀*L*(ε^2*r*layerSize K.val+3*ε*(b₀*pairAtZero U⁻¹ K.val)) := by
    refine (div_le_div_of_nonneg_right (return_operator p hg he hs (F Y-Y))
      (Real.sqrt_nonneg _)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (upper195 p hg he hs hi K) (mul_nonneg dp (sq_nonneg _))
  have y : layerSize ((E Z).val-Z.val)≤ε*r*(d₀*pairAtZero U⁻¹ K.val) := by
    refine (div_le_div_of_nonneg_right (lo.near Z) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (leading_return_read p hg he hs K) (mul_nonneg he hr)
  have eq : E (trueReturn U⁻¹ ε E F K)-E ((ε:ℂ) • Z)=(ε:ℂ) • (H-(E Z-Z)) := by
    rw [trueReturn,LinearEquiv.apply_symm_apply,map_smul,smul_sub]
    unfold H
    rw [weighted_return_sub,reverse_sub]
    unfold Z leadingReturn Y
    simp only [smul_sub]
    abel
  have t := inverse_difference E lo.inverse (trueReturn U⁻¹ ε E F K) ((ε:ℂ) • Z)
  have a := congrArg (fun K : S => K.val) eq
  change (E _).val-(E _).val=(ε:ℂ) • (H.val-((E Z).val-Z.val)) at a
  rw [a,coeff_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he] at t
  refine (div_le_div_of_nonneg_right t (Real.sqrt_nonneg _)).trans ?_
  rw [←mul_assoc,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (div_le_div_of_nonneg_right (coeff_sub _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add x y

end
end SlabHeat3D.EulerSum
