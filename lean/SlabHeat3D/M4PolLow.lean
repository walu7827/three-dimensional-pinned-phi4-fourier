import SlabHeat3D.M4PolPair

/-!
# M4: the generator on the lowest grade of the trial, read by an arbitrary test

technical.tex, end of the proof of (weak): the trial starts at degree four, so its lowest grade
`O_4Z_0` is met by the degree-two grade of the test through the first descent alone
(`pair_low_desc`; there is no grade below to rise from and no degree-two diagonal), and
`pair_polar_low` is the degree-four case of `pair_polar_three`:
`⟨x,𝒦O_4Z⟩=-n[-ε4!⟨𝖱x_2,E_4Z⟩+4!⟨x_4,E_4(Q_4Z)⟩+ε6!⟨x_6,E_6𝖱Z⟩]`.
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace

variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "H" => Lp ℝ 2 (gibbs n M ν g ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε
local notation "GR" => grV (n:=n) (M:=M) hν hg hε
local notation "v" => realTrial hν hg hε
local notation "KP" => gibbsK (n:=n) (M:=M) hν hg hε
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "O" => slotObservable hν hg hε

include hν hg hε in
/-- **The degree-two test reads the lowest trial grade by the first descent**:
`⟨O_2h,𝒦O_4Z⟩=-n(-ε4!⟨𝖱h,E_4Z⟩)`. -/
theorem pair_low_desc (hn : 0<n) (m : ℕ) (hm : 2 ≤ m+1) {U A : Matrix I I ℝ} (inv : A*U=1) {r : ℝ}
    {O₄ : symmetricTensors J (2*(0+1)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E₄ Q₄}
    (hD : DiagonalGradeEstimate U ν g ε r O₄ E₄ Q₄)
    {Z : SlotArray J (2*(0+1)+2)} (hZ : SlotSymmetric Z) (w : PS (2*(m+1))) (ew : (w : H)=(O U Z).val)
    (h : SlotArray J (2*0+2)) :
    ⟪(O U h).val,(KP (2*(m+1)) w : H)⟫_ℝ=-(n:ℝ)*(-ε*(((2*(0+1)+2).factorial:ℝ)*
      ∑ t,slotRaise A h t*((E₄ (symC Z hZ)).val t).re)) := by
  have hw : (w : H) ∈ gibbsNextGrade (n:=n) (M:=M) hν hg hε (2*(2-1)) := by
    rw [ew]; exact (O U Z).property
  obtain ⟨p,hp,e⟩ := grade_poly hν hg hε m ⟨2,by omega⟩ w
  have gw : GR m ⟨2,by omega⟩ w=w := by rw [grV_of_grade hν hg hε m w hw (by omega) ⟨2,by omega⟩,if_pos rfl]
  rw [gw] at e
  have hp' : Pol (2*(m+1)) p := pad_same_parity hp (by simp; omega) (by omega)
  have hp4 : Pol (2*0+4) p := hp
  have e' : v hp'.temperate=(w : H) := e
  rw [gibbsK_rep hν hg hε _ hp' _ e'.symm,transit_smul hν hg hε hp' hp4,inner_smul_right]
  have e4 : v hp4.temperate=(O U Z).val := by rw [← ew]; exact e
  rw [real_descent_pair (i:=0) hν hg hε hn inv hD h hZ hp4 e4]

set_option maxHeartbeats 1000000 in
include hν hg hε in
/-- **The generator on the lowest trial grade `O_4Z`, read by the test `x`**:
`⟨x,𝒦O_4Z⟩=-n[-ε4!⟨𝖱x_2,E_4Z⟩+4!⟨x_4,E_4(Q_4Z)⟩+ε6!⟨x_6,E_6𝖱Z⟩]`. -/
theorem pair_polar_low (hn : 0<n) (m : ℕ) (hm : 4 ≤ m+1) {U A : Matrix I I ℝ} (inv : A*U=1)
    {r₂ r₃ r₄ : ℝ}
    {O₂ : symmetricTensors J (2*(0+1)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E₂ Q₂}
    (hD₂ : DiagonalGradeEstimate U ν g ε r₂ O₂ E₂ Q₂)
    {O₃ : symmetricTensors J (2*(1+1)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E₃ Q₃}
    (hD₃ : DiagonalGradeEstimate U ν g ε r₃ O₃ E₃ Q₃)
    {O₄ : symmetricTensors J (2*(2+1)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E₄ Q₄}
    (hD₄ : DiagonalGradeEstimate U ν g ε r₄ O₄ E₄ Q₄)
    {Z : SlotArray J (2*(0+1)+2)} (hZ : SlotSymmetric Z) (w : PS (2*(m+1))) (ew : (w : H)=(O U Z).val)
    (x : PS (2*(m+1)))
    (h₁ : SlotArray J (2*0+2))
    (e₁ : (O U h₁).val=((GR m ⟨1,by omega⟩ x : PS (2*(m+1))) : H))
    {h₂ : SlotArray J (2*(0+1)+2)} (hh₂ : SlotSymmetric h₂)
    (e₂ : (O U h₂).val=((GR m ⟨2,by omega⟩ x : PS (2*(m+1))) : H))
    {h₃ : SlotArray J (2*(1+1)+2)} (hh₃ : SlotSymmetric h₃)
    (e₃ : (O U h₃).val=((GR m ⟨3,by omega⟩ x : PS (2*(m+1))) : H)) :
    ⟪(x : H),(KP (2*(m+1)) w : H)⟫_ℝ=-(n:ℝ)*(
      -ε*(((2*(0+1)+2).factorial:ℝ)*∑ t,slotRaise A h₁ t*((E₂ (symC Z hZ)).val t).re)+
      ((2*(0+1)+2).factorial:ℝ)*∑ t,h₂ t*((E₂ (Q₂ (symC Z hZ))).val t).re+
      ε*(((2*(1+1)+2).factorial:ℝ)*∑ t,h₃ t*((E₃ (symC (slotRaise A Z) (slot_raise_symmetric A Z))).val t).re)) := by
  have hw : (w : H) ∈ gibbsNextGrade (n:=n) (M:=M) hν hg hε (2*(2-1)) := by
    rw [ew]; exact (O U Z).property
  have g0 : ∀ (d : ℕ) (k : Fin (m+2)),(k:ℕ) ≠ 2 → ((GR m k w : PS (2*(m+1))) : H)=(O U (0 : SlotArray J (d+2))).val := by
    intro d k hk
    rw [grV_of_grade hν hg hε m w hw (by omega) k,if_neg hk,slotObs_zero]; rfl
  have g1 : ∀ k : Fin (m+2),(k:ℕ)=2 → ((GR m k w : PS (2*(m+1))) : H)=(O U Z).val := by
    intro k hk
    rw [grV_of_grade hν hg hε m w hw (by omega) k,if_pos hk,ew]
  have z0 : ∀ {d : ℕ} (h0 : SlotSymmetric (0 : SlotArray J (d+1))),symC 0 h0=0 := fun h0 => symC_zero' h0 rfl
  rw [pair_test_three hν hg hε hn m (l:=2) (by omega) (by omega) w hw x]
  have p1 := pair_low_desc hν hg hε hn m (by omega) inv hD₂ hZ w ew h₁
  have p2 := graded_identity (i:=0) hν hg hε hn m (by omega) w inv hD₂ hD₃ hh₂ (alo:=0) (fun _ _ => rfl)
    (g0 _ ⟨1,by omega⟩ (by simp)).symm hZ (g1 ⟨2,by omega⟩ rfl).symm (ahi:=0) (fun _ _ => rfl)
    (g0 _ ⟨3,by omega⟩ (by simp)).symm
  have p3 := graded_identity (i:=1) hν hg hε hn m (by omega) w inv hD₃ hD₄ hh₃ hZ
    (g1 ⟨2,by omega⟩ rfl).symm (a:=0) (fun _ _ => rfl) (g0 _ ⟨3,by omega⟩ (by simp)).symm (ahi:=0)
    (fun _ _ => rfl) (g0 _ ⟨4,by omega⟩ (by simp)).symm
  rw [e₁] at p1; rw [e₂] at p2; rw [e₃] at p3
  have q1 : ((GR m ⟨2-1,by omega⟩ x : PS (2*(m+1))) : H)=((GR m ⟨1,by omega⟩ x : PS (2*(m+1))) : H) := rfl
  rw [q1,p1,p2,p3]
  simp only [z0,slotRaise_zero',map_zero,ZeroMemClass.coe_zero,Pi.zero_apply,Complex.zero_re,mul_zero,
    Finset.sum_const_zero]
  ring

end

end SlabHeat3D
