import SlabHeat3D.DiagonalCoefficient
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

/-- R20 (175), first line, with the actual diagonal projection Q,
the same Gram operator A as (173) and (174), and the R21 §2 budget.
The two legs in D are disjoint from the differentiated leg. -/
theorem diagonal_drift_first_line {b : ℕ} {C : ℝ} (hb : k+1≤b) (hc : driftExponent ν g≤C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10) :
    let r := Real.exp (2*gradeExponent ν g*((b:ℝ)+1)^4)
    ∃ (O : S →ₗ[ℂ] (Ph → ℂ)) (A : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (Q : S →ₗ[ℂ] S),
      (∀ K,IsGibbsGrade U γ K.val (O K)) ∧
      (∀ K p t,A K (slotPerm p t)=A K t) ∧
      (∀ H K : S,Integrable (fun x => conj (O H x)*O K x) γ ∧
        (∫ x,conj (O H x)*O K x ∂γ)=((k+1).factorial:ℂ)*∑ t,conj (H.val t)*A K.val t) ∧
      (∀ K P,IsDiagonalOutput ν g ε O K P ↔ P=Q K) ∧
      ∀ K : S,
        (∑ t,‖A K.val t-K.val t‖^2)≤(ε*r)^2*cMass K.val ∧
        (∑ t,‖A K.val t-K.val t+3*(ε:ℂ)*∑ s : LegPair (k+1),twoLegAction U⁻¹ s K.val t‖^2)≤
          (ε^2*r)^2*cMass K.val ∧
        cLength (A (Q K).val-diagonalDriftApprox U U⁻¹ ε K.val)≤
          ε^2*Real.exp (C*((b:ℝ)+1)^4)*cLength K.val := by
  have sm := drift_small hg hc he small
  obtain ⟨O,ho⟩ := linear_gibbs_grade (n:=n) (M:=M) hν hg he hs hb hc small
  obtain ⟨A,sym,pair,err⟩ := orthogonal_degree_gram (n:=n) (M:=M) hν hg he hs hb le_rfl sm
  have bij := tensor_gram_bijective A sym (mul_nonneg he (Real.exp_pos _).le)
    (sm.trans_lt (by norm_num)) (fun K => (err K.val K.property).1)
  have e (H K : S) := pair _ _ _ _ (ho H) (ho K)
  obtain ⟨Q,hq⟩ := diagonal_coefficient hν hg he hs O ho A bij e
  refine ⟨O,A,Q,ho,sym,e,hq,fun K => ⟨(err K.val K.property).1,?_,?_⟩⟩
  · have t := (err K.val K.property).2
    simp only [top_first_two_legs hν hg he hs K.val K.property,neg_mul,sub_neg_eq_add] at t
    exact t
  · exact diagonal_coefficient_error hν hg he hs hb hc small O ho A sym
      (fun H P => (e H P).2) ((hq K (Q K)).mpr rfl)

end
end SlabHeat3D
