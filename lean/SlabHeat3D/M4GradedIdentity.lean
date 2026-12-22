import SlabHeat3D.M4GradedEq
import SlabHeat3D.M4GradedPair
import SlabHeat3D.SlotDescent

/-!
# M4: the graded identity of le:gr-weak

growing.tex, le:gr-weak, in degree `j` of `W`: pairing `𝒦y` with a test grade
`O_jh` gives, through le:graded,

`⟨O_jh,𝒦y⟩=-n[j!⟨h,E(Qy_j)⟩+εj!⟨h,E𝖱y_{j-2}⟩-ε(j+2)!⟨𝖱h,E'y_{j+2}⟩]`,

with `E,E'` the true Gram operators and `Q` the true diagonal output at degrees
`j`, `j+2`. The last term is the descent, "the adjoint of the rise under momentum
reversal", which "reads three equal-site position legs of `x_{i+2}`".
-/

namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexConjugate InnerProductSpace

variable {n M i : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "v" => realTrial hν hg he
local notation "O" => slotObservable hν hg he
local notation "H" => Lp ℝ 2 (gibbs n M ν g ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg he
local notation "GR" => grV (n:=n) (M:=M) hν hg he
local notation "KP" => gibbsK (n:=n) (M:=M) hν hg he

include hν hg he in
/-- **The descent pairing with the true Gram operator one degree up.** -/
theorem real_descent_pair (hn : 0<n) {U A : Matrix I I ℝ} (inv : A*U=1) {r : ℝ}
    {O₂ : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E₂ Q₂}
    (hD : DiagonalGradeEstimate U ν g ε r O₂ E₂ Q₂)
    (h : SlotArray J (2*i+2)) {b : SlotArray J (2*(i+1)+2)} (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : Pol (2*i+4) p) (e : v hp.temperate=(O U b).val) :
    ⟪(O U h).val,v (physical_trial_generator_temperate ν g ε 0 hp.temperate)⟫_ℝ=
      -ε*(((2*(i+1)+2).factorial:ℝ)*∑ t,slotRaise A h t*((E₂ (symC b hb)).val t).re) := by
  have dp := slot_descent_pair hν hg he (d:=2*i) hn U A inv h b hp e
  have pr : ⟪(O U h).val,gibbsGradeProjection hν hg he (2*i)
      (v (physical_trial_generator_temperate ν g ε 0 hp.temperate))⟫_ℝ=
      ⟪(O U h).val,v (physical_trial_generator_temperate ν g ε 0 hp.temperate)⟫_ℝ := by
    unfold gibbsGradeProjection
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (O U h).property]
  rw [← pr,dp,real_gram_pair hν hg he hD (a:=slotRaise A h) (slot_raise_symmetric A h) hb]
  rfl

include hν hg he in
/-- **The graded identity.** Paired with a test grade `O_jh` of degree
`j=2(i+2)`, `𝒦y` gives the diagonal output, the rise from degree `j-2` and the
descent from degree `j+2`, each with its true Gram operator. -/
theorem graded_identity (hn : 0<n) (m : ℕ) (hm : i+3 ≤ m+1) (y : PS (2*(m+1)))
    {U A : Matrix I I ℝ} (inv : A*U=1) {r r₂ : ℝ}
    {O₁ : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate U ν g ε r O₁ E Q)
    {O₂ : symmetricTensors J (2*(i+2)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E₂ Q₂}
    (hD₂ : DiagonalGradeEstimate U ν g ε r₂ O₂ E₂ Q₂)
    {h : SlotArray J (2*(i+1)+2)} (hh : SlotSymmetric h)
    {alo : SlotArray J (2*i+2)} (hlo : SlotSymmetric alo)
    (elo : (O U alo).val=((GR m ⟨i+1,by omega⟩ y : PS (2*(m+1))) : H))
    {a : SlotArray J (2*(i+1)+2)} (ha : SlotSymmetric a)
    (emid : (O U a).val=((GR m ⟨i+2,by omega⟩ y : PS (2*(m+1))) : H))
    {ahi : SlotArray J (2*(i+2)+2)} (hhi : SlotSymmetric ahi)
    (ehi : (O U ahi).val=((GR m ⟨i+3,by omega⟩ y : PS (2*(m+1))) : H)) :
    ⟪(O U h).val,(KP (2*(m+1)) y : H)⟫_ℝ=-(n:ℝ)*(
      ((2*(i+1)+2).factorial:ℝ)*∑ t,h t*((E (Q (symC a ha))).val t).re+
      ε*(((2*(i+1)+2).factorial:ℝ)*∑ t,h t*((E (symC (slotRaise A alo) (slot_raise_symmetric A alo))).val t).re)-
      ε*(((2*(i+2)+2).factorial:ℝ)*∑ t,slotRaise A h t*((E₂ (symC ahi hhi)).val t).re)) := by
  have hw : (O U h).val ∈ gibbsNextGrade (n:=n) (M:=M) hν hg he (2*(((⟨i+2,by omega⟩ : Fin (m+2)):ℕ)-1)) :=
    (O U h).property
  rw [pair_three hν hg he hn m ⟨i+2,by omega⟩ (by simp) (by simp; omega) y hw]
  have f1 : (⟨((⟨i+2,by omega⟩ : Fin (m+2)):ℕ)-1,by simp; omega⟩ : Fin (m+2))=⟨i+1,by omega⟩ :=
    Fin.ext (by simp)
  have f3 : (⟨((⟨i+2,by omega⟩ : Fin (m+2)):ℕ)+1,by simp; omega⟩ : Fin (m+2))=⟨i+3,by omega⟩ :=
    Fin.ext (by simp)
  rw [f1,f3]
  obtain ⟨plo,hplo,eplo⟩ := grade_poly hν hg he m ⟨i+1,by omega⟩ y
  obtain ⟨pm,hpm,epm⟩ := grade_poly hν hg he m ⟨i+2,by omega⟩ y
  obtain ⟨phi,hphi,ephi⟩ := grade_poly hν hg he m ⟨i+3,by omega⟩ y
  rw [kp_grade hν hg he m _ y hplo eplo,kp_grade hν hg he m _ y hpm epm,kp_grade hν hg he m _ y hphi ephi]
  simp only [inner_smul_right]
  have r1 := real_rise_pair hν hg he inv h hlo (f:=plo) hplo (eplo.trans elo.symm)
  rw [real_gram_pair hν hg he hD hh (slot_raise_symmetric A alo)] at r1
  have r2 := real_diag_pair hν hg he hD hh ha (f:=pm) hpm (epm.trans emid.symm)
  have r3 := real_descent_pair hν hg he hn inv hD₂ h hhi (p:=phi) hphi (ephi.trans ehi.symm)
  rw [r1,r2,r3]
  ring

end

end SlabHeat3D
