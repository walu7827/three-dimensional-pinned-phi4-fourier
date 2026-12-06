import SlabHeat3D.Slice194Dual
import SlabHeat3D.Slice194Pair
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {l : ℕ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "γ" => gibbs n M ν 1 ε
local notation "V" => slabVolume n M
local notation "X" => ComplexSlots (SlabCoord (Site n M)) (l+1)
local notation "Ph" => Phase n M
local notation "F" => driftCost ν 1
open Fin.CommRing
open scoped Matrix.Norms.L2Operator
local notation "H₀" => harmonicAction U
local notation "Z₀" => selectedDrift U U⁻¹
local notation "M₀" => massShift194 (star194 U ν ε) U
local notation "S" => symmetricTensors (SlabCoord (Site n M)) (l+1)
local notation "j₀" => ((l+1:ℕ):ℝ)

theorem sub_size194 (x y : X) : layerSize (x-y)≤layerSize x+layerSize y := by
  unfold layerSize
  rw [←add_div]
  exact div_le_div_of_nonneg_right (coeff_sub _ _) (Real.sqrt_nonneg _)

/-- Substitute the paper's candidate in the very Gram equation
which defines the diagonal coefficient. -/
theorem close_diagonal194 {r : ℝ} {o : S →ₗ[ℂ] (Ph → ℂ)} {E : S ≃ₗ[ℂ] S} {q : S →ₗ[ℂ] S}
    (diag : DiagonalGradeEstimate U ν 1 ε r o E q) (rp : 0≤r) (K Y₁ Z₁ : S)
    (hy : Y₁.val=H₀ K.val) (hz : Z₁.val=Z₀ K.val) {w : ℝ} (wp : 0≤w)
    (weak : ∀ H : S,‖∑ i,conj (H.val i)*((E (q K)).val-front194 p a s K.val) i‖/V≤
      w*layerSize H.val) :
    layerSize ((q K).val-H₀ K.val-(3*(ε:ℂ)) • Z₀ K.val-(ε:ℂ)^2 • M₀ K.val)≤
      2*(w+(layerSize ((∑ h,slicedPair194 U γ h K.val)+((-3:ℂ)*ε) • allPairs U⁻¹ Y₁.val-
          (E Y₁).val-(ε:ℂ)^2 • M₀ K.val)+
        layerSize ((3*(ε:ℂ)) • ((E Z₁).val-Z₁.val))+
        ε^2*(ε*r*(j₀*forceGapCost ν*F*layerSize K.val)))) := by
  let T : S := ⟨M₀ K.val,mass_sym194 p a s K.property⟩
  let P₁ := Y₁+(3*(ε:ℂ)) • Z₁+(ε:ℂ)^2 • T
  have near : layerSize ((ε:ℂ)^2 • ((E T).val-T.val))≤
      ε^2*(ε*r*(j₀*forceGapCost ν*F*layerSize K.val)) := by
    rw [smul_layer_size,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a]
    have w₁ := div_le_div_of_nonneg_right (diag.near T) (Real.sqrt_nonneg V)
    rw [mul_div_assoc] at w₁
    have cost := mass_size194 p a s K.property
    exact mul_le_mul_of_nonneg_left
      (w₁.trans (mul_le_mul_of_nonneg_left cost (mul_nonneg a rp))) (sq_nonneg _)
  have inv := diag.inverse (E (q K-P₁))
  rw [LinearEquiv.symm_apply_apply,map_sub] at inv
  have e : (q K-P₁).val=(q K).val-H₀ K.val-(3*(ε:ℂ)) • Z₀ K.val-(ε:ℂ)^2 • M₀ K.val := by
    change (q K).val-(Y₁.val+(3*(ε:ℂ)) • Z₁.val+(ε:ℂ)^2 • T.val)=_
    rw [hy,hz]
    unfold T
    simp only
    abel
  rw [←e]
  have h := div_le_div_of_nonneg_right inv (Real.sqrt_nonneg V)
  rw [mul_div_assoc] at h
  refine h.trans (mul_le_mul_of_nonneg_left ((dual194 (E (q K)) _ wp weak (E P₁)).trans
    (add_le_add le_rfl ?_)) (by norm_num))
  refine le_trans ?_ (add_le_add le_rfl near)
  refine le_trans ?_ ((sub_size194 _ _).trans (add_le_add (sub_size194 _ _) le_rfl))
  apply le_of_eq
  congr 1
  unfold P₁ front194
  rw [map_add,map_add,map_smul,map_smul,selected_leg_cancellation]
  simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,hy,hz,T,neg_mul,neg_smul,smul_sub]
  abel

end
end SlabHeat3D.EulerSum
