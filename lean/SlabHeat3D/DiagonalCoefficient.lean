import SlabHeat3D.GeneratorDual
import SlabHeat3D.SymmetricDrift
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

/-- Characterization of the coefficient of the actual orthogonal
projection of L O_j K back to degree j. Only the finite grade is
used. No density of polynomials in the ambient space is needed. -/
def IsDiagonalOutput (ν g ε : ℝ) (O : S →ₗ[ℂ] (Ph → ℂ)) (K P : S) : Prop :=
  ∀ H : S,Integrable (fun x => conj (O H x)*equilibriumAction ν g ε (O K) x) (gibbs n M ν g ε) ∧
    Integrable (fun x => conj (O H x)*O P x) (gibbs n M ν g ε) ∧
    (∫ x,conj (O H x)*equilibriumAction ν g ε (O K) x ∂gibbs n M ν g ε)=(∫ x,conj (O H x)*O P x ∂gibbs n M ν g ε)

theorem diagonal_coefficient (O : S →ₗ[ℂ] (Ph → ℂ)) (ho : ∀ K,IsGibbsGrade U γ K.val (O K))
    (A : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (bij : Function.Bijective (tensorGramDual A))
    (pair : ∀ H K : S,Integrable (fun x => conj (O H x)*O K x) γ ∧
      (∫ x,conj (O H x)*O K x ∂γ)=((k+1).factorial:ℂ)*∑ t,conj (H.val t)*A K.val t) :
    ∃ Q : S →ₗ[ℂ] S,∀ K P,IsDiagonalOutput ν g ε O K P ↔ P=Q K := by
  obtain ⟨Z,hz⟩ := generator_dual hν hg he hs O ho
  let E := LinearEquiv.ofBijective (tensorGramDual A) bij
  have fac : ((k+1).factorial:ℂ)≠0 := by exact_mod_cast (Nat.factorial_pos (k+1)).ne'
  have e (K P H : S) :
      (∫ x,conj (O (tensorConj H) x)*equilibriumAction ν g ε (O K) x ∂γ)=
        (∫ x,conj (O (tensorConj H) x)*O P x ∂γ) ↔ E P H=Z K H := by
    rw [(pair _ _).2,hz,eq_div_iff fac]
    change _ ↔ (∑ t,H.val t*A P.val t)*_=_
    simp only [tensorConj,starRingEnd_self_apply]
    rw [mul_comm (∑ t,H.val t*A P.val t),eq_comm]
  refine ⟨E.symm.toLinearMap.comp Z,fun K P => ?_⟩
  change _ ↔ P=E.symm (Z K)
  rw [show (P=E.symm (Z K)) ↔ E P=Z K from ⟨fun h => h ▸ E.apply_symm_apply _,
    fun h => E.injective (h.trans (E.apply_symm_apply _).symm)⟩]
  constructor
  · intro h
    apply LinearMap.ext; intro H
    exact (e K P H).mp (h (tensorConj H)).2.2
  · intro h H
    refine ⟨(orthogonal_generator_pair hν hg he hs (ho H) (ho K)).1,(pair H P).1,?_⟩
    simpa only [tensor_conj_twice] using
      (e K P (tensorConj H)).mpr (LinearMap.congr_fun h (tensorConj H))

theorem diagonal_coefficient_error {b : ℕ} {C : ℝ} (hb : k+1≤b) (hc : driftExponent ν g≤C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    (O : S →ₗ[ℂ] (Ph → ℂ)) (ho : ∀ K,IsGibbsGrade U γ K.val (O K))
    (A : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (sym : ∀ K p t,A K (slotPerm p t)=A K t)
    (pair : ∀ H P : S,(∫ x,conj (O H x)*O P x ∂γ)=
      ((k+1).factorial:ℂ)*∑ t,conj (H.val t)*A P.val t)
    {K P : S} (hp : IsDiagonalOutput ν g ε O K P) :
    cLength (A P.val-diagonalDriftApprox U U⁻¹ ε K.val)≤
      ε^2*Real.exp (C*((b:ℝ)+1)^4)*cLength K.val := by
  let w : S := ⟨A P.val-diagonalDriftApprox U U⁻¹ ε K.val,
    fun p t => congrArg₂ (· - ·) (sym _ p t) (diagonal_drift_symmetric U U⁻¹ ε K.property p t)⟩
  apply symmetric_error_norm w (by unfold cLength; positivity)
  intro H
  have h := (diagonal_drift_form hν hg he hs hb hc small H.property K.property (ho H) (ho K)).2
  have fac : ((k+1).factorial:ℂ)≠0 := by exact_mod_cast (Nat.factorial_pos (k+1)).ne'
  rw [(hp H).2.2,pair,mul_div_cancel_left₀ _ fac] at h
  simp only [w,Pi.sub_apply,mul_sub,sum_sub_distrib]
  exact h.trans_eq (by ring)

end
end SlabHeat3D
