import SlabHeat3D.M4QDiagB

/-!
# M4: the middle term of the polarized pairing at second order

`pair_polar_three` contains `n·(d)!·∑_t h₂(t)Re E₂(Q₂K)(t)`. growing.tex le:gr-identities
line 4 replaces `Q₂K` by `R K=𝖢_jK+3ε·(selected drift)+ε²·(mass shift)`. `R K` is a symmetric
tensor (`resTensor`: the three pieces keep slot symmetry, `mass_shift_symmetric`), and by
`gram_pair_second` and `diag_qB` the replacement costs `√(∑h₂²)(1+ερ)√V·ε²·diagQ`
(`pair_second_q`).
-/

namespace SlabHeat3D.EulerSum
open Finset Matrix MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem leg194_perm {k : ℕ} (A : Matrix J J ℝ) (p : Equiv.Perm (Fin k)) (h : Fin k) {K : (Fin k → J) → ℂ}
    (hk : ∀ q t,K (slotPerm q t)=K t) (a : Fin k → J) :
    leg194 A h K (slotPerm p a)=leg194 A (p h) K a := by
  apply sum_congr rfl; intro r _
  have e : Function.update (slotPerm p a) h r=slotPerm p (Function.update a (p h) r) := by
    funext j
    change Function.update (slotPerm p a) h r j=Function.update a (p h) r (p j)
    by_cases eq : j=h
    · subst j; simp
    rw [Function.update_of_ne eq,Function.update_of_ne (p.injective.ne eq)]
    rfl
  rw [e,hk]; rfl

theorem mass_shift_symmetric {k : ℕ} (D : Matrix J J ℝ) (B : Matrix I I ℝ) {K : (Fin (k+1) → J) → ℂ}
    (hk : ∀ q t,K (slotPerm q t)=K t) (p : Equiv.Perm (Fin (k+1))) (a : Fin (k+1) → J) :
    massShift194 D B K (slotPerm p a)=massShift194 D B K a := by
  simp only [massShift194,Pi.neg_apply,Finset.sum_apply,leg194_perm _ p _ hk]
  congr 1
  exact Equiv.sum_comp p (fun h => leg194 (D*(energyDriftMatrix B)ᵀ) h K a)

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

/-- **The second-order replacement of the diagonal output** as a symmetric tensor. -/
def resTensor {k : ℕ} (K : symmetricTensors J (k+1)) : symmetricTensors J (k+1) :=
  ⟨harmonicAction U K.val+(3*(ε:ℂ)) • selectedDrift U U⁻¹ K.val+
      (ε:ℂ)^2 • massShift194 (star194 U ν ε) U K.val,fun q t => by
    simp only [Pi.add_apply,Pi.smul_apply,harmonic_action_symmetric U K.property,
      selected_drift_symmetric U U⁻¹ K.property,mass_shift_symmetric _ U K.property]⟩

include p a s in
/-- **The middle term of `pair_polar_three` at second order**: replacing `Q₂K` by `R K`
costs `√(∑h²)(1+ερ)√V·ε²·diagQ`. -/
theorem pair_second_q {k : ℕ} {ρ : ℝ} {o : symmetricTensors J (k+3) →ₗ[ℂ] (Phase n M → ℂ)}
    {E : symmetricTensors J (k+3) ≃ₗ[ℂ] symmetricTensors J (k+3)}
    {q : symmetricTensors J (k+3) →ₗ[ℂ] symmetricTensors J (k+3)}
    (diag : DiagonalGradeEstimate (k:=k+2) U ν 1 ε ρ o E q) (ρp : 0 ≤ ρ)
    (sm : ε*Real.exp (2*gradeExponent ν 1*((((k+1+1+1):ℕ):ℝ)+1)^4) ≤ 1/10)
    (sm2 : forceGapCost ν*ε^2 ≤ 1)
    (sm3 : ε*Real.exp (max 0 (degreeExponent ν 1)*(((k+2:ℕ):ℝ)+1)^4) ≤ 1/10)
    (sm4 : ε*Real.exp (max 0 (degreeExponent ν 1)*(((k+1:ℕ):ℝ)+1)^4) ≤ 1/10)
    (x : symmetricTensors J (k+3)) (rb : ℕ) {r : ℕ} {c δ β CL : ℝ}
    (ha : RowQ U (shortChart U) r c δ) (hal : RowQ U (shortChart U*(energyDriftMatrix U)ᵀ) r c δ)
    (hi : RowQ U (shortChart U⁻¹) r c δ) (hil : RowQ U (shortChart U⁻¹*(energyDriftMatrix U)ᵀ) r c δ)
    (hL : ‖(energyDriftMatrix U)ᵀ‖ ≤ CL) (h1 : 1 ≤ CL) (βp : 0 ≤ β) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (read : ∀ {d : ℕ} (e : MarkLayout (k+3) d) (u v : Equiv.Perm I) (i c : Bool),
      cLength (read193 ![u,v] U 0 e ![i,c] x.val) ≤ β) (h : (Fin (k+3) → J) → ℝ) :
    |∑ t,h t*((E (q x)).val t).re-∑ t,h t*((E (resTensor p a s x)).val t).re| ≤
      Real.sqrt (∑ t,h t^2)*((1+ε*ρ)*(Real.sqrt (slabVolume n M)*
        (ε^2*diagQ ν ε ρ k rb (tq r c δ β (cLength x.val)/Real.sqrt (slabVolume n M)) (layerSize x.val) CL))) := by
  have g := gram_pair_second diag h x (resTensor p a s x)
  have d := diag_qB p a s diag ρp sm sm2 sm3 sm4 x rb ha hal hi hil hL h1 βp hc hδ read
  have vp := Real.sqrt_pos_of_pos (slab_volume_pos (n:=n) (M:=M))
  have e : (q x).val-(resTensor p a s x).val=(q x).val-harmonicAction U x.val-(3*(ε:ℂ)) • selectedDrift U U⁻¹ x.val-
      (ε:ℂ)^2 • massShift194 (star194 U ν ε) U x.val := by
    simp only [resTensor]; abel
  have cl : cLength ((q x).val-(resTensor p a s x).val) ≤ Real.sqrt (slabVolume n M)*
      (ε^2*diagQ ν ε ρ k rb (tq r c δ β (cLength x.val)/Real.sqrt (slabVolume n M)) (layerSize x.val) CL) := by
    rw [e]
    exact ((div_le_iff₀ vp).1 d).trans_eq (mul_comm _ _)
  refine g.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cl ?_) (Real.sqrt_nonneg _))
  nlinarith [mul_nonneg a ρp]

end
end SlabHeat3D.EulerSum
