import SlabHeat3D.InverseDriftError
import SlabHeat3D.InverseDriftBudget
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

/-- One realization of (173)–(175). The two estimates in (175)
refer to the same projection and the same invertible Gram operator. -/
structure DiagonalGradeEstimate (W : Matrix (Site n M) (Site n M) ℝ)
    (v g' e r : ℝ)
    (O : symmetricTensors (SlabCoord (Site n M)) (k+1) →ₗ[ℂ] (Phase n M → ℂ))
    (E : symmetricTensors (SlabCoord (Site n M)) (k+1) ≃ₗ[ℂ]
      symmetricTensors (SlabCoord (Site n M)) (k+1))
    (Q : symmetricTensors (SlabCoord (Site n M)) (k+1) →ₗ[ℂ]
      symmetricTensors (SlabCoord (Site n M)) (k+1)) : Prop where
  grade : ∀ K,IsGibbsGrade W (gibbs n M v g' e) K.val (O K)
  gram : ∀ H K,Integrable (fun x => conj (O H x)*O K x) (gibbs n M v g' e) ∧
    (∫ x,conj (O H x)*O K x ∂gibbs n M v g' e)=((k+1).factorial:ℂ)*∑ t,conj (H.val t)*(E K).val t
  projection : ∀ K Y,IsDiagonalOutput v g' e O K Y ↔ Y=Q K
  inverse : ∀ K,cLength (E.symm K).val≤2*cLength K.val
  near : ∀ K,cLength ((E K).val-K.val)≤e*r*cLength K.val
  taylor : ∀ K,cLength ((E K).val-K.val+(3*(e:ℂ)) • allPairs W⁻¹ K.val)≤e^2*r*cLength K.val
  first : ∀ K,cLength ((E (Q K)).val-diagonalDriftApprox W W⁻¹ e K.val)≤e^2*r*cLength K.val
  second : ∀ K,cLength ((Q K).val-diagonalApprox W W⁻¹ e K.val)≤e^2*r*cLength K.val

/-- R20 (175), including the second line, throughout the common
highest-degree range of R21 §2. -/
theorem diagonal_drift_second_line {b : ℕ} {C : ℝ} (hb : j≤b) (hc : diagonalExponent ν g≤C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10) :
    ∃ (O : S →ₗ[ℂ] (Ph → ℂ)) (E : S ≃ₗ[ℂ] S) (Q : S →ₗ[ℂ] S),
      DiagonalGradeEstimate U ν g ε (Real.exp (C*((b:ℝ)+1)^4)) O E Q := by
  let q := ((b:ℝ)+1)^4
  let r := Real.exp (2*gradeExponent ν g*q)
  let R := Real.exp (driftExponent ν g*q)
  have sm := inverse_drift_small hg hc he small
  have sm' := drift_small hg le_rfl he sm
  obtain ⟨O,A,Q,ho,sym,pair,proj,err⟩ :=
    diagonal_drift_first_line (n:=n) (M:=M) hν hg he hs hb le_rfl sm
  have rp : 0≤r := (Real.exp_pos _).le
  obtain ⟨E,act,inv⟩ := symmetric_gram_equiv A sym (mul_nonneg he rp) sm'
    (fun K => (err K).1)
  have a (K : S) : cLength (A K.val-K.val)≤ε*r*cLength K.val :=
    coeff_of_square (mul_nonneg he rp) (err K).1
  have t (K : S) : cLength (A K.val-K.val+(3*(ε:ℂ)) • allPairs U⁻¹ K.val)≤
      ε^2*r*cLength K.val :=
    coeff_of_square (mul_nonneg (sq_nonneg _) rp) (err K).2.1
  have fp := zero_le_one.trans (drift_cost_one (ν:=ν) hg)
  have qp : 0≤q := by unfold q; positivity
  have le : R≤Real.exp (C*q) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ((drift_le_diagonal hg).trans hc) qp)
  have le' : r≤Real.exp (C*q) := le_trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (show 0≤6*F by positivity)) qp)) le
  refine ⟨O,E,Q,ho,?_,proj,inv,?_,?_,?_,?_⟩
  · intro H K; rw [act]; exact pair H K
  · intro K; rw [act]
    exact (a K).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left le' he) (coeff_nonneg _))
  · intro K; rw [act]
    exact (t K).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left le' (sq_nonneg _)) (coeff_nonneg _))
  · intro K; rw [act]
    exact (err K).2.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left le (sq_nonneg _)) (coeff_nonneg _))
  · intro K
    exact (inverse_drift_error hν hg he hs A E act inv rp a t K (Q K) (err K).2.2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (inverse_drift_budget hg hb hc) (sq_nonneg _)) (coeff_nonneg _))

end
end SlabHeat3D
