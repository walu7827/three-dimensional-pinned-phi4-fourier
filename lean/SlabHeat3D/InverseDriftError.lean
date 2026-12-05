import SlabHeat3D.GradeGramEquiv
import SlabHeat3D.SelectedDriftBound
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

/-- The explicit second line of (175), before the operator remainder. -/
def diagonalApprox (W A : Matrix I I ℝ) (ε : ℝ) (K : X → ℂ) :=
  harmonicAction W K+(3*(ε:ℂ)) • selectedDrift W A K

theorem diagonal_approx_symmetric (W A : Matrix I I ℝ) (ε : ℝ) {K : X → ℂ}
    (hk : ∀ p t,K (slotPerm p t)=K t) (p : Equiv.Perm (Fin j)) (t : X) :
    diagonalApprox W A ε K (slotPerm p t)=diagonalApprox W A ε K t := by
  simp only [diagonalApprox,Pi.add_apply,Pi.smul_apply,
    harmonic_action_symmetric W hk,selected_drift_symmetric W A hk]

/-- Apply the same M_j to the proposed second line. Its discrepancy
from the exact product consists of three controlled terms. -/
theorem diagonal_product_error (W A : Matrix I I ℝ) (ε : ℝ)
    (M' : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (K Q : X → ℂ) :
    let H := harmonicAction W K
    let Z := selectedDrift W A K
    M' Q-M' (diagonalApprox W A ε K)=
      (M' Q-diagonalDriftApprox W A ε K)-
      (M' H-H+(3*(ε:ℂ)) • allPairs A H)-(3*(ε:ℂ)) • (M' Z-Z) := by
  dsimp only
  rw [selected_leg_cancellation,diagonalApprox,map_add,map_smul,smul_sub]
  abel

include he in
theorem inverse_drift_error (A : (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (E : S ≃ₗ[ℂ] S) (act : ∀ K,(E K).val=A K.val)
    (inv : ∀ K,cLength (E.symm K).val≤2*cLength K.val)
    {r R : ℝ} (hr : 0≤r)
    (near : ∀ K : S,cLength (A K.val-K.val)≤ε*r*cLength K.val)
    (taylor : ∀ K : S,cLength (A K.val-K.val+(3*(ε:ℂ)) • allPairs U⁻¹ K.val)≤
      ε^2*r*cLength K.val)
    (K Q : S) (first : cLength (A Q.val-diagonalDriftApprox U U⁻¹ ε K.val)≤
      ε^2*R*cLength K.val) :
    cLength (Q.val-diagonalApprox U U⁻¹ ε K.val)≤
      ε^2*(2*(R+r*((j:ℝ)*F)+3*r*(2*(j:ℝ)^2*P^4*F)))*cLength K.val := by
  let H : S := ⟨harmonicAction U K.val,harmonic_action_symmetric U K.property⟩
  let Z : S := ⟨selectedDrift U U⁻¹ K.val,selected_drift_symmetric U U⁻¹ K.property⟩
  let Y : S := ⟨diagonalApprox U U⁻¹ ε K.val,diagonal_approx_symmetric U U⁻¹ ε K.property⟩
  have h := inverse_difference E inv Q Y
  rw [act,act] at h
  change cLength (Q.val-diagonalApprox U U⁻¹ ε K.val)≤
    2*cLength (A Q.val-A (diagonalApprox U U⁻¹ ε K.val)) at h
  rw [diagonal_product_error] at h
  have a := (taylor H).trans (mul_le_mul_of_nonneg_left
    (harmonic_action_length hν hg he hs K.property) (by positivity : 0≤ε^2*r))
  have z := (near Z).trans (mul_le_mul_of_nonneg_left
    (selected_drift_length hν hg he hs K.property) (by positivity : 0≤ε*r))
  have t : cLength ((3*(ε:ℂ)) • (A Z.val-Z.val))≤
      3*ε*(ε*r*(2*(j:ℝ)^2*P^4*F*cLength K.val)) := by
    rw [coeff_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he,
      show ‖(3:ℂ)‖=(3:ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left z (by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_left ((coeff_sub _ _).trans
    (add_le_add ((coeff_sub _ _).trans (add_le_add first a)) t)) (by norm_num : (0:ℝ)≤2)).trans_eq ?_)
  ring

end
end SlabHeat3D
