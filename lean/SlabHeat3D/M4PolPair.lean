import SlabHeat3D.M4GradedIdentity
import SlabHeat3D.M4PolGrade
import SlabHeat3D.SlotLinearity

/-!
# M4: the generator on one grade of the test polynomial, read by an arbitrary test

technical.tex, end of the proof of (weak): the test `x` is arbitrary through degree `d_*`, and
`⟨x,𝒦Z_pol⟩` is read grade by grade. For a true Gibbs grade `w` of degree `2l` only the three
neighbouring grades of `x` meet `𝒦w` (`pair_test_three`): lower grades by "no deep return"
(`pair_below`, which also covers the constants), higher grades because `𝒦` raises the degree by at
most two (`pair_low`).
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

include hν hg hε in
/-- Anything of degree `≤2l'-4` does not meet `𝒦` of the grade `l'` (no deep return). -/
theorem pair_below (hn : 0<n) (m : ℕ) (l' : Fin (m+2)) (h2 : 2 ≤ (l':ℕ)) (y : PS (2*(m+1)))
    {w : H} (wm : w ∈ PS (2*(l':ℕ)-4)) :
    ⟪w,(KP (2*(m+1)) (GR m l' y) : H)⟫_ℝ=0 := by
  obtain ⟨p,hp,e⟩ := grade_poly hν hg hε m l' y
  have hp' : Pol (2*(m+1)) p := pad_same_parity hp (by omega) (by omega)
  have e' : v hp'.temperate=((GR m l' y : PS (2*(m+1))) : H) := e
  rw [gibbsK_rep hν hg hε _ hp' _ e'.symm]
  have hp4 : Pol ((2*(l':ℕ)-4)+4) p := by rw [show 2*(l':ℕ)-4+4=2*(l':ℕ) by omega]; exact hp
  have mq : v hp4.temperate ∈ gibbsNextGrade (n:=n) (M:=M) hν hg hε (2*(l':ℕ)-4+2) := by
    have := grV_next hν hg hε m l' (by omega) y
    rw [show 2*(l':ℕ)-4+2=2*((l':ℕ)-1) by omega]
    change v hp.temperate ∈ _
    rw [e]; exact this
  have o := generator_no_deep_return hν hg hε hn hp4 mq
  have t := transit_smul hν hg hε hp hp4
  rw [t,inner_smul_right,o w wm,mul_zero]

set_option maxHeartbeats 1000000 in
include hν hg hε in
/-- **Only the three neighbouring grades of the test meet `𝒦w`.** For a true Gibbs grade `w` of
degree `2l`, `2≤l≤m`, `⟨x,𝒦w⟩=∑_{l'=l-1}^{l+1}⟨Π_{2l'}x,𝒦w⟩`. -/
theorem pair_test_three (hn : 0<n) (m : ℕ) {l : ℕ} (h2 : 2 ≤ l) (hl : l ≤ m) (w : PS (2*(m+1)))
    (hw : (w : H) ∈ gibbsNextGrade (n:=n) (M:=M) hν hg hε (2*(l-1))) (x : PS (2*(m+1))) :
    ⟪(x : H),(KP (2*(m+1)) w : H)⟫_ℝ=
      ⟪((GR m ⟨l-1,by omega⟩ x : PS (2*(m+1))) : H),(KP (2*(m+1)) w : H)⟫_ℝ+
      ⟪((GR m ⟨l,by omega⟩ x : PS (2*(m+1))) : H),(KP (2*(m+1)) w : H)⟫_ℝ+
      ⟪((GR m ⟨l+1,by omega⟩ x : PS (2*(m+1))) : H),(KP (2*(m+1)) w : H)⟫_ℝ := by
  set L : Fin (m+2) := ⟨l,by omega⟩
  have ew : (KP (2*(m+1)) w : H)=(KP (2*(m+1)) (GR m L w) : H) := by
    rw [grV_of_grade hν hg hε m w hw (by omega) L,if_pos rfl]
  have ex : x=∑ i,GR m i x := by
    have := congrArg (fun T => T x) (grV_sum hν hg hε m)
    simpa using this.symm
  conv_lhs => rw [ex]
  rw [Submodule.coe_sum,sum_inner]
  set lo : Fin (m+2) := ⟨l-1,by omega⟩
  set hi : Fin (m+2) := ⟨l+1,by omega⟩
  have d1 : lo ≠ L := fun e => by have := congrArg Fin.val e; simp [lo,L] at this; omega
  have d2 : lo ≠ hi := fun e => by have := congrArg Fin.val e; simp [lo,hi] at this
  have d3 : L ≠ hi := fun e => by have := congrArg Fin.val e; simp [L,hi] at this
  rw [← Finset.sum_subset (subset_univ {lo,L,hi})]
  · rw [sum_insert (by simp [d1,d2]),sum_insert (by simp [d3]),sum_singleton,add_assoc]
  · intro l' _ hl'
    simp only [mem_insert,mem_singleton,not_or] at hl'
    obtain ⟨a,b,c⟩ := hl'
    have a' : (l':ℕ) ≠ l-1 := fun e => a (Fin.ext e)
    have b' : (l':ℕ) ≠ l := fun e => b (Fin.ext e)
    have c' : (l':ℕ) ≠ l+1 := fun e => c (Fin.ext e)
    rw [ew]
    clear ew
    rcases Nat.lt_or_ge (l':ℕ) l with h|h
    · -- lower grades: degree `≤2l'≤2l-4`
      apply pair_below hν hg hε hn m L (by simp [L]; omega) w
      obtain ⟨p,hp,e⟩ := grade_poly hν hg hε m l' x
      rw [← e]
      have m1 : v hp.temperate ∈ PS (2*(l':ℕ)) := real_trial_mem hν hg hε hp
      have m2 := polySpace_mono hν hg hε (show (l':ℕ) ≤ l-2 by omega) m1
      have e3 : 2*(L:ℕ)-4=2*(l-2) := by simp [L]; omega
      rw [e3]; exact m2
    · exact pair_low hν hg hε m l' L (by simp [L]; omega) w (grV_next hν hg hε m l' (by omega) x)

variable {i : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "O" => slotObservable hν hg hε

theorem slotObs_zero {d : ℕ} (U : Matrix I I ℝ) : (O U (0 : SlotArray J (d+2))).val=0 := by
  have := slot_observable_scale hν hg hε U (0:ℝ) (0 : SlotArray J (d+2))
  rw [zero_smul,zero_smul] at this
  rw [this]; rfl

theorem symC_zero' {d : ℕ} {a : SlotArray J (d+1)} (ha : SlotSymmetric a) (h0 : a=0) : symC a ha=0 := by
  subst h0; apply Subtype.ext; funext t; simp [symC,cSlots]

theorem slotRaise_zero' {d : ℕ} (A : Matrix I I ℝ) : slotRaise A (0 : SlotArray J (d+1))=0 := by
  funext t
  simp [slotRaise,slotSym,slotInsert,slotCubic]

set_option maxHeartbeats 4000000 in
include hν hg hε in
/-- **The generator on one grade `O_jZ` of the test polynomial, read by the test `x`.**
For `Z` of degree `j=2(i+3)` and the top coefficients `x_{j-2},x_j,x_{j+2}` of `x`:
`⟨x,𝒦O_jZ⟩=-n[-ε j!⟨𝖱x_{j-2},E_jZ⟩+j!⟨x_j,E_j(Q_jZ)⟩+ε(j+2)!⟨x_{j+2},E_{j+2}𝖱Z⟩]`. -/
theorem pair_polar_three (hn : 0<n) (m : ℕ) (hm : i+5 ≤ m+1) {U A : Matrix I I ℝ} (inv : A*U=1)
    {r₁ r₂ r₃ r₄ : ℝ}
    {O₁ : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E₁ Q₁}
    (hD₁ : DiagonalGradeEstimate U ν g ε r₁ O₁ E₁ Q₁)
    {O₂ : symmetricTensors J (2*(i+2)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E₂ Q₂}
    (hD₂ : DiagonalGradeEstimate U ν g ε r₂ O₂ E₂ Q₂)
    {O₃ : symmetricTensors J (2*(i+3)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E₃ Q₃}
    (hD₃ : DiagonalGradeEstimate U ν g ε r₃ O₃ E₃ Q₃)
    {O₄ : symmetricTensors J (2*(i+4)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E₄ Q₄}
    (hD₄ : DiagonalGradeEstimate U ν g ε r₄ O₄ E₄ Q₄)
    {Z : SlotArray J (2*(i+2)+2)} (hZ : SlotSymmetric Z) (w : PS (2*(m+1))) (ew : (w : H)=(O U Z).val)
    (x : PS (2*(m+1)))
    {h₁ : SlotArray J (2*(i+1)+2)} (hh₁ : SlotSymmetric h₁)
    (e₁ : (O U h₁).val=((GR m ⟨i+2,by omega⟩ x : PS (2*(m+1))) : H))
    {h₂ : SlotArray J (2*(i+2)+2)} (hh₂ : SlotSymmetric h₂)
    (e₂ : (O U h₂).val=((GR m ⟨i+3,by omega⟩ x : PS (2*(m+1))) : H))
    {h₃ : SlotArray J (2*(i+3)+2)} (hh₃ : SlotSymmetric h₃)
    (e₃ : (O U h₃).val=((GR m ⟨i+4,by omega⟩ x : PS (2*(m+1))) : H)) :
    ⟪(x : H),(KP (2*(m+1)) w : H)⟫_ℝ=-(n:ℝ)*(
      -ε*(((2*(i+2)+2).factorial:ℝ)*∑ t,slotRaise A h₁ t*((E₂ (symC Z hZ)).val t).re)+
      ((2*(i+2)+2).factorial:ℝ)*∑ t,h₂ t*((E₂ (Q₂ (symC Z hZ))).val t).re+
      ε*(((2*(i+3)+2).factorial:ℝ)*∑ t,h₃ t*((E₃ (symC (slotRaise A Z) (slot_raise_symmetric A Z))).val t).re)) := by
  have hw : (w : H) ∈ gibbsNextGrade (n:=n) (M:=M) hν hg hε (2*((i+3)-1)) := by
    rw [ew]; exact (O U Z).property
  have g0 : ∀ (d : ℕ) (k : Fin (m+2)),(k:ℕ) ≠ i+3 → ((GR m k w : PS (2*(m+1))) : H)=(O U (0 : SlotArray J (d+2))).val := by
    intro d k hk
    rw [grV_of_grade hν hg hε m w hw (by omega) k,if_neg hk,slotObs_zero]; rfl
  have g1 : ∀ k : Fin (m+2),(k:ℕ)=i+3 → ((GR m k w : PS (2*(m+1))) : H)=(O U Z).val := by
    intro k hk
    rw [grV_of_grade hν hg hε m w hw (by omega) k,if_pos hk,ew]
  have z0 : ∀ {d : ℕ} (h0 : SlotSymmetric (0 : SlotArray J (d+1))),symC 0 h0=0 := fun h0 => symC_zero' h0 rfl
  rw [pair_test_three hν hg hε hn m (l:=i+3) (by omega) (by omega) w hw x]
  have p1 := graded_identity (i:=i) hν hg hε hn m (by omega) w inv hD₁ hD₂ hh₁ (alo:=0) (fun _ _ => rfl)
    (g0 _ ⟨i+1,by omega⟩ (by simp)).symm (a:=0) (fun _ _ => rfl) (g0 _ ⟨i+2,by omega⟩ (by simp)).symm hZ
    (g1 ⟨i+3,by omega⟩ rfl).symm
  have p2 := graded_identity (i:=i+1) hν hg hε hn m (by omega) w inv hD₂ hD₃ hh₂ (alo:=0) (fun _ _ => rfl)
    (g0 _ ⟨i+2,by omega⟩ (by simp)).symm hZ (g1 ⟨i+3,by omega⟩ rfl).symm (ahi:=0) (fun _ _ => rfl)
    (g0 _ ⟨i+4,by omega⟩ (by simp)).symm
  have p3 := graded_identity (i:=i+2) hν hg hε hn m (by omega) w inv hD₃ hD₄ hh₃ hZ
    (g1 ⟨i+3,by omega⟩ rfl).symm (a:=0) (fun _ _ => rfl) (g0 _ ⟨i+4,by omega⟩ (by simp)).symm (ahi:=0)
    (fun _ _ => rfl) (g0 _ ⟨i+5,by omega⟩ (by simp)).symm
  rw [e₁] at p1; rw [e₂] at p2; rw [e₃] at p3
  have q1 : ((GR m ⟨i+3-1,by omega⟩ x : PS (2*(m+1))) : H)=((GR m ⟨i+2,by omega⟩ x : PS (2*(m+1))) : H) := rfl
  rw [q1,p1,p2,p3]
  simp only [z0,slotRaise_zero',map_zero,ZeroMemClass.coe_zero,Pi.zero_apply,Complex.zero_re,mul_zero,
    Finset.sum_const_zero]
  ring


include hν hg hε in
/-- A grade is read only by the same grade of the test: `⟨x,w⟩=⟨Π_{2l}x,w⟩`. -/
theorem pair_grade_proj (m : ℕ) {l : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m+1) (w : PS (2*(m+1)))
    (hw : (w : H) ∈ gibbsNextGrade (n:=n) (M:=M) hν hg hε (2*(l-1))) (x : PS (2*(m+1))) :
    ⟪(x : H),(w : H)⟫_ℝ=⟪((GR m ⟨l,by omega⟩ x : PS (2*(m+1))) : H),(w : H)⟫_ℝ := by
  have ew : GR m ⟨l,by omega⟩ w=w := by rw [grV_of_grade hν hg hε m w hw hl ⟨l,by omega⟩,if_pos rfl]
  have e1 : ⟪x,w⟫_ℝ=⟪GR m ⟨l,by omega⟩ x,w⟫_ℝ := by
    conv_lhs => rw [← ew]
    rw [← ContinuousLinearMap.adjoint_inner_left,grV_adj hν hg hε m]
  exact e1

include hν hg hε in
/-- **`⟨x,O_jZ⟩=j!⟨x_j,E_jZ⟩`** with the true Gram operator at degree `j=2(i+2)`. -/
theorem pair_polar_gram (m : ℕ) (hm : i+3 ≤ m+1) {U : Matrix I I ℝ} {r : ℝ}
    {O₂ : symmetricTensors J (2*(i+2)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E₂ Q₂}
    (hD₂ : DiagonalGradeEstimate U ν g ε r O₂ E₂ Q₂)
    {Z : SlotArray J (2*(i+2)+2)} (hZ : SlotSymmetric Z) (w : PS (2*(m+1))) (ew : (w : H)=(O U Z).val)
    (x : PS (2*(m+1))) {h₂ : SlotArray J (2*(i+2)+2)} (hh₂ : SlotSymmetric h₂)
    (e₂ : (O U h₂).val=((GR m ⟨i+3,by omega⟩ x : PS (2*(m+1))) : H)) :
    ⟪(x : H),(w : H)⟫_ℝ=((2*(i+2)+2).factorial:ℝ)*∑ t,h₂ t*((E₂ (symC Z hZ)).val t).re := by
  have hw : (w : H) ∈ gibbsNextGrade (n:=n) (M:=M) hν hg hε (2*((i+3)-1)) := by
    rw [ew]; exact (O U Z).property
  rw [pair_grade_proj hν hg hε m (l:=i+3) (by omega) (by omega) w hw x,← e₂,ew]
  exact real_gram_pair hν hg hε hD₂ hh₂ hZ

end

end SlabHeat3D
