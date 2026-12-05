import SlabHeat3D.ReturnLeading
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "TG" => Function.HasTemperateGrowth
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "Θ" => momentumReverse (n:=n) (M:=M)
local notation "L" => equilibriumAction ν g ε
variable {B : Matrix (Site n M) (Site n M) ℝ}

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "V" => slabVolume n M
local notation "P₀" => (1+1/ν)
local notation "S₀" => symmetricTensors J (k+1)
local notation "T₀" => symmetricTensors J (k+3)
local notation "S" => symmetricTensors J (k+1)
local notation "T" => symmetricTensors J (k+3)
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

/-- R20 after (175). The first order descent has the two reversals
and factorial ratio. Both Gram defects enter at second order. -/
theorem return_expansion (lo : DiagonalGradeEstimate U ν g ε r O E Q)
    (hi : DiagonalGradeEstimate U ν g ε r P F W) (hr : 0≤r) (K : T) :
    cLength ((trueReturn U⁻¹ ε E F K).val-(ε:ℂ) • (leadingReturn U⁻¹ K).val)≤
      4*returnCost ν k*P₀^2*r*ε^2*cLength K.val := by
  let Z := leadingReturn U⁻¹ K
  let Y := reverseTensor K
  let X := reverseTensor (weightedReturn U⁻¹ (F Y-Y))
  let d := returnCost ν k*P₀^2
  have dp : 0≤d := mul_nonneg (return_cost_nonneg k hν) (sq_nonneg _)
  have z : cLength Z.val≤d*cLength K.val := by
    simpa only [Z,leadingReturn,d,reverse_length] using return_operator hν hg he hs (reverseTensor K)
  have x : cLength X.val≤d*(ε*r*cLength K.val) := by
    refine (return_operator hν hg he hs (F Y-Y)).trans (mul_le_mul_of_nonneg_left ?_ dp)
    simpa only [Y,reverse_length] using hi.near Y
  have y := (lo.near Z).trans (mul_le_mul_of_nonneg_left z (mul_nonneg he hr))
  have eq : E (trueReturn U⁻¹ ε E F K)-E ((ε:ℂ) • Z)=(ε:ℂ) • (X-(E Z-Z)) := by
    rw [trueReturn,LinearEquiv.apply_symm_apply,map_smul,smul_sub]
    unfold X
    rw [weighted_return_sub,reverse_sub]
    unfold Z leadingReturn Y
    simp only [smul_sub]
    abel
  refine (inverse_difference E lo.inverse (trueReturn U⁻¹ ε E F K) ((ε:ℂ) • Z)).trans ?_
  have a := congrArg (fun H : S => H.val) eq
  change (E _).val-(E _).val=(ε:ℂ) • (X.val-((E Z).val-Z.val)) at a
  rw [a,coeff_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((coeff_sub _ _).trans (add_le_add x y)) he) (by norm_num : (0:ℝ)≤2)).trans_eq ?_
  unfold d; ring

theorem return_normalized (lo : DiagonalGradeEstimate U ν g ε r O E Q)
    (hi : DiagonalGradeEstimate U ν g ε r P F W) (hr : 0≤r) (K : T) :
    cLength (trueReturn U⁻¹ ε E F K).val/Real.sqrt V≤
      returnCost ν k*(ε*pairAtZero U⁻¹ K.val)+
      4*returnCost ν k*P₀^2*r*(ε^2*(cLength K.val/Real.sqrt V)) := by
  have h := coeff_add ((trueReturn U⁻¹ ε E F K).val-(ε:ℂ) • (leadingReturn U⁻¹ K).val)
    ((ε:ℂ) • (leadingReturn U⁻¹ K).val)
  rw [sub_add_cancel] at h
  have a := h.trans (add_le_add (return_expansion hν hg he hs lo hi hr K) le_rfl)
  rw [coeff_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he] at a
  refine (div_le_div_of_nonneg_right a (Real.sqrt_nonneg _)).trans ?_
  rw [add_div,mul_div_assoc ε]
  have b := mul_le_mul_of_nonneg_left (leading_return_read hν hg he hs K) he
  exact (add_le_add le_rfl b).trans_eq (by ring)

end
end SlabHeat3D
