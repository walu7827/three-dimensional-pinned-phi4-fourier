import SlabHeat3D.DiagonalDriftSecondLine
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "TG" => Function.HasTemperateGrowth
local notation "B" => energyDriftMatrix U
local notation "V" => slabVolume n M
local notation "X" => Fin (k+1) → J
local notation "F" => driftCost ν g
local notation "S" => symmetricTensors J (k+1)
local notation "j" => (k+1:ℕ)
local notation "P" => (1+1/ν)

theorem coeff_pair_le {Z : Type*} [Fintype Z] (a b : Z → ℂ) :
    ‖∑ t,conj (a t)*b t‖≤cLength a*cLength b := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,RCLike.norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖a i‖) (fun i => ‖b i‖)

/-- Restore j factorial and the original slab volume in the
interacting Gibbs norm. Both follow from the same Gram pairing. -/
theorem grade_star_transfer {O : S →ₗ[ℂ] (Ph → ℂ)} {E : S ≃ₗ[ℂ] S} {Q : S →ₗ[ℂ] S}
    {r : ℝ} (h : DiagonalGradeEstimate U ν g ε r O E Q) (small : ε*r≤1/10) (K : S) :
    Integrable (fun x => ‖O K x‖^2) γ ∧
    Real.sqrt (testPower ν g ε (O K))≤
      Real.sqrt (2*(Nat.factorial j:ℝ))*(cLength K.val/Real.sqrt V) := by
  obtain ⟨i,e⟩ := h.gram K K
  obtain ⟨hi,t⟩ := complex_square_real i
  have l := coeff_nonneg K.val
  have near : cLength (E K).val≤2*cLength K.val := by
    have a := coeff_add ((E K).val-K.val) K.val
    rw [sub_add_cancel] at a
    linarith only [a,h.near K,mul_le_mul_of_nonneg_right small l,l]
  have eq := congrArg norm (t.symm.trans e)
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_natCast] at eq
  have p : (∫ x,‖O K x‖^2 ∂γ)≤2*(Nat.factorial j:ℝ)*cLength K.val^2 := by
    refine (le_abs_self _).trans (eq.le.trans ?_)
    exact (mul_le_mul_of_nonneg_left ((coeff_pair_le _ _).trans
      (mul_le_mul_of_nonneg_left near l)) (Nat.cast_nonneg _)).trans_eq (by ring)
  refine ⟨hi,?_⟩
  rw [testPower,Real.sqrt_div (integral_nonneg (fun _ => sq_nonneg _)),←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simpa only [Real.sqrt_mul (by positivity : 0≤2*(Nat.factorial j:ℝ)),Real.sqrt_sq l]
    using Real.sqrt_le_sqrt p

end
end SlabHeat3D
