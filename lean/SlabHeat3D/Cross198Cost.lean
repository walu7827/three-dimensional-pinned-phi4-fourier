import SlabHeat3D.Cross198Projection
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
local notation "U" => hartreeEnergyRoot n M p hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "X" => ComplexSlots J 6
local notation "Z₅" => symmetricDegrees J 5
local notation "D" => fun k : ℕ => Real.exp (chartExponent ν g (variationExponent ν g)*((k:ℝ)+1)^2)
local notation "V" => slabVolume n M
local notation "O" => physicalGrade p hg he U
local notation "H₄" => ComplexSlots J 4
local notation "r₄" => fun K : X => (-120*(ε:ℂ)) • return197 U false (Equiv.refl _) K
local notation "a₆" => (D 6+2*D 5*D 6)*Real.sqrt (Nat.factorial 6:ℝ)
local notation "b₆" => 2*D 6*Real.sqrt (Nat.factorial 6:ℝ)
local notation "a₄" => Real.sqrt (Nat.factorial 4:ℝ)

/-- Compare to a proposed four-tensor H in the original volume norm.
The second estimate pays the further projection of H onto lower grades. -/
theorem cost198 (small : ε*D 5≤1/2) (le : ε≤1)
    (K : X) (hk : ∀ σ a,K (slotPerm σ a)=K a) (H : H₄) :
    let q := ε^2*layerSize K
    let r := a₆*q+a₄*layerSize (r₄ K-H)
    ∃ z : Z₅,energyAppellTensor U γ K-O K=lowerEvaluation U γ z.val ∧
      cLength (z.val-fourth198 H)/Real.sqrt V≤r ∧ ε*layerSize H≤b₆*q+r := by
  intro q r
  obtain ⟨z,eq,sz,err⟩ := projection198 p hg he hs small K hk
  have fac : cLength (factorialInput K)=Real.sqrt (Nat.factorial 6:ℝ)*cLength K := by
    unfold cLength cMass
    rw [factorial_input_power,Real.sqrt_mul (by positivity)]
  rw [fac] at sz err
  have div := Real.sqrt_nonneg V
  have b : cLength (z.val-fourth198 H)/Real.sqrt V≤r := by
    have h := coeff_add (z.val-fourth198 (r₄ K)) (fourth198 (r₄ K-H))
    have t := h.trans (add_le_add err (le_refl _))
    rw [fourth_sub198,sub_add_sub_cancel] at t
    rw [←fourth_sub198,fourth_length198] at t
    refine (div_le_div_of_nonneg_right t div).trans_eq ?_
    unfold r q layerSize
    ring
  refine ⟨z,eq,b,?_⟩
  have z₀ : ε*(cLength z.val/Real.sqrt V)≤b₆*q := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right sz div) he).trans_eq ?_
    unfold q layerSize
    ring
  have a := coeff_sub z.val (z.val-fourth198 H)
  rw [sub_sub_cancel,fourth_length198] at a
  have one : 1≤a₄ := by norm_num [Nat.factorial,Real.one_le_sqrt]
  have h := div_le_div_of_nonneg_right
    ((le_mul_of_one_le_left (coeff_nonneg H) one).trans a) div
  rw [add_div] at h
  refine (mul_le_mul_of_nonneg_left h he).trans ?_
  rw [mul_add]
  exact add_le_add z₀ ((mul_le_of_le_one_left
    (div_nonneg (coeff_nonneg _) div) le).trans b)

end
end SlabHeat3D.EulerSum
