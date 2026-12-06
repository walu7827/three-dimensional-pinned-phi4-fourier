import SlabHeat3D.CoefficientLength
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {Z : Type*} [Fintype Z] {k : ℕ}
local notation "X" => Fin k → Z
local notation "S" => symmetricTensors Z k

/-- The actual top Gram matrix restricted to symmetric tensors.
The near-identity estimate controls its inverse in coefficient norm. -/
theorem symmetric_gram_equiv (A : (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (sym : ∀ K p t,A K (slotPerm p t)=A K t) {δ : ℝ} (hd : 0≤δ) (small : δ≤1/10)
    (near : ∀ K : S,(∑ t,‖A K.val t-K.val t‖^2)≤δ^2*cMass K.val) :
    ∃ E : S ≃ₗ[ℂ] S,(∀ K,(E K).val=A K.val) ∧
      ∀ K,cLength (E.symm K).val≤2*cLength K.val := by
  let T : S →ₗ[ℂ] S := (A.comp (symmetricTensors Z k).subtype).codRestrict _
    (fun K => sym K.val)
  have lo (K : S) : cLength K.val≤2*cLength (T K).val := by
    have a : cLength (A K.val-K.val)≤δ*cLength K.val := coeff_of_square hd (near K)
    have e := coeff_sub (A K.val) (A K.val-K.val)
    rw [sub_sub_cancel] at e
    change cLength K.val≤2*cLength (A K.val)
    linarith only [a,e,mul_le_mul_of_nonneg_right small (coeff_nonneg K.val),coeff_nonneg K.val]
  have inj : Function.Injective T := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro K h
    have t := lo K
    rw [h] at t
    exact Subtype.ext (coeff_zero (by simpa [cLength,cMass] using t))
  let E := LinearEquiv.ofBijective T ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  refine ⟨E,fun _ => rfl,fun K => ?_⟩
  have e : T (E.symm K)=K := E.apply_symm_apply K
  simpa only [e] using lo (E.symm K)

theorem inverse_difference (E : S ≃ₗ[ℂ] S)
    (bound : ∀ K,cLength (E.symm K).val≤2*cLength K.val) (x y : S) :
    cLength (x.val-y.val)≤2*cLength ((E x).val-(E y).val) := by
  have h := bound (E x-E y)
  rw [map_sub,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] at h
  exact h

end
end SlabHeat3D
