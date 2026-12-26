import SlabHeat3D.M4PolLow

/-!
# M4: the trial read by an arbitrary test, all levels together

technical.tex, end of the proof of (weak): "Pairing against `x` moves their interior evolution onto
`Π_W𝒦^*x`. The uncancelled terms are the first return, the final time value, artificial damping and
the last rise." For trial grades `O_{j_i}Z_i` with `Z_{i+1}'=Y_{i+1}+nε𝖱Z_i` (the recursion with the
rise split off), the test reading of `∑_i(𝒦O_{j_i}Z_i+O_{j_i}Z_i')` is, level by level, the
remainder `Y_i`, the diagonal `-nQ`, and the descent `nε⟨𝖱x_{j_i-2},E_{j_i}Z_i⟩`; the rise of each
level cancels exactly against the rise in the derivative of the next one (the same Gram operator
`E_{j_{i+1}}` meets both), and only the last rise is left (`trial_read`).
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
/-- **`⟨x,O_jZ⟩=j!⟨x_j,E_jZ⟩`** at every degree `j=2k+2`. -/
theorem pair_gram_k (m k : ℕ) (hk : k ≤ m) {U : Matrix I I ℝ} {r : ℝ}
    {Ok : symmetricTensors J (2*k+1+1) →ₗ[ℂ] (Ph → ℂ)} {Ek Qk}
    (hD : DiagonalGradeEstimate U ν g ε r Ok Ek Qk)
    {Z : SlotArray J (2*k+2)} (hZ : SlotSymmetric Z) (w : PS (2*(m+1))) (ew : (w : H)=(O U Z).val)
    (x : PS (2*(m+1))) {h : SlotArray J (2*k+2)} (hh : SlotSymmetric h)
    (e : (O U h).val=((GR m ⟨k+1,by omega⟩ x : PS (2*(m+1))) : H)) :
    ⟪(x : H),(w : H)⟫_ℝ=((2*k+2).factorial:ℝ)*∑ t,h t*((Ek (symC Z hZ)).val t).re := by
  have hw : (w : H) ∈ gibbsNextGrade (n:=n) (M:=M) hν hg hε (2*((k+1)-1)) := by
    rw [ew]; exact (O U Z).property
  rw [pair_grade_proj hν hg hε m (l:=k+1) (by omega) (by omega) w hw x,← e,ew]
  exact real_gram_pair hν hg hε hD hh hZ

omit [NeZero M] in
/-- `symC` is additive and real-homogeneous. -/
theorem symC_add_smul {d : ℕ} {a b : SlotArray J (d+1)} (ha : SlotSymmetric a) (hb : SlotSymmetric b) (c : ℝ)
    (hab : SlotSymmetric (a+c • b)) : symC (a+c • b) hab=symC a ha+(c:ℂ) • symC b hb := by
  apply Subtype.ext; funext t
  simp [symC,cSlots]

theorem re_sum_lin {ι : Type*} [Fintype ι] (h : ι → ℝ) (u w : ι → ℂ) (c : ℝ) :
    (∑ t,h t*((u+(c:ℂ) • w) t).re)=(∑ t,h t*(u t).re)+c*∑ t,h t*(w t).re := by
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul,mul_add,
    sum_add_distrib,mul_sum]
  congr 1; exact sum_congr rfl fun _ _ => by ring

/-- The rise of level `i` read by the test grade two degrees up (it cancels). -/
def riseRd (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1)) (A : Matrix I I ℝ) (Z : ∀ i,SlotArray J (2*(i+1)+2)) (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) : ℝ :=
  (n:ℝ)*ε*(((2*(i+2)+2).factorial:ℝ)*∑ t,h (i+2) t*((Eg (i+2) (symC (slotRaise A (Z i))
    (slot_raise_symmetric A (Z i)))).val t).re)

/-- What is left of level `i`: the remainder `Y_i`, the diagonal `-nQ` and the descent. -/
def levelRd (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1)) (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1)) (A : Matrix I I ℝ) (Z Y : ∀ i,SlotArray J (2*(i+1)+2)) (hZ : ∀ i,SlotSymmetric (Z i))
    (hY : ∀ i,SlotSymmetric (Y i)) (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) : ℝ :=
  ((2*(i+1)+2).factorial:ℝ)*∑ t,h (i+1) t*((Eg (i+1) (symC (Y i) (hY i))).val t).re-
  (n:ℝ)*(((2*(i+1)+2).factorial:ℝ)*∑ t,h (i+1) t*((Eg (i+1) (Qg (i+1) (symC (Z i) (hZ i)))).val t).re)+
  (n:ℝ)*ε*(((2*(i+1)+2).factorial:ℝ)*∑ t,slotRaise A (h i) t*((Eg (i+1) (symC (Z i) (hZ i))).val t).re)

set_option maxHeartbeats 4000000 in
include hν hg hε in
/-- **The trial read by an arbitrary test.** With `Z_0'=Y_0` and `Z_{i+1}'=Y_{i+1}+nε𝖱Z_i`,
`⟨x,∑_{i≤m'}(𝒦O_{j_i}Z_i+O_{j_i}Z_i')⟩=∑_{i≤m'}(\text{level }i)-(\text{rise of level }m')`. -/
theorem trial_read (hn : 0<n) (m mm : ℕ) (hmm : mm+4 ≤ m+1) {U A : Matrix I I ℝ} (inv : A*U=1)
    (rg : ℕ → ℝ) (Og : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] (Ph → ℂ))
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (hD : ∀ k,k ≤ mm+3 → DiagonalGradeEstimate U ν g ε (rg k) (Og k) (Eg k) (Qg k))
    (Z Z' Y : ∀ i,SlotArray J (2*(i+1)+2)) (hZ : ∀ i,SlotSymmetric (Z i)) (hZ' : ∀ i,SlotSymmetric (Z' i))
    (hY : ∀ i,SlotSymmetric (Y i)) (hY0 : Z' 0=Y 0)
    (hrec : ∀ i,Z' (i+1)=Y (i+1)+((n:ℝ)*ε) • slotRaise A (Z i))
    (w w' : ℕ → PS (2*(m+1))) (ew : ∀ i,i ≤ mm → (w i : H)=(O U (Z i)).val)
    (ew' : ∀ i,i ≤ mm → (w' i : H)=(O U (Z' i)).val)
    (x : PS (2*(m+1))) (h : ∀ k,SlotArray J (2*k+2)) (hh : ∀ k,SlotSymmetric (h k))
    (eh : ∀ k (hk : k ≤ m),(O U (h k)).val=((GR m ⟨k+1,by omega⟩ x : PS (2*(m+1))) : H)) :
    ∑ i ∈ range (mm+1),(⟪(x : H),(KP (2*(m+1)) (w i) : H)⟫_ℝ+⟪(x : H),(w' i : H)⟫_ℝ)=
      ∑ i ∈ range (mm+1),levelRd (ε:=ε) Eg Qg A Z Y hZ hY h i-riseRd (ε:=ε) Eg A Z h mm := by
  -- the generator on each level
  have kp : ∀ i,i ≤ mm → ⟪(x : H),(KP (2*(m+1)) (w i) : H)⟫_ℝ=
      -(n:ℝ)*(((2*(i+1)+2).factorial:ℝ)*∑ t,h (i+1) t*((Eg (i+1) (Qg (i+1) (symC (Z i) (hZ i)))).val t).re)+
      (n:ℝ)*ε*(((2*(i+1)+2).factorial:ℝ)*∑ t,slotRaise A (h i) t*((Eg (i+1) (symC (Z i) (hZ i))).val t).re)-
      riseRd (ε:=ε) Eg A Z h i := by
    intro i hi
    rcases i with _|i'
    · have := pair_polar_low hν hg hε hn m (by omega) inv (hD 1 (by omega)) (hD 2 (by omega)) (hD 3 (by omega)) (hZ 0) (w 0) (ew 0 (Nat.zero_le _)) x
        (h 0) (eh 0 (by omega)) (hh 1) (eh 1 (by omega)) (hh 2) (eh 2 (by omega))
      rw [this]; simp only [riseRd]; ring
    · have := pair_polar_three (i:=i') hν hg hε hn m (by omega) inv (hD (i'+1) (by omega)) (hD (i'+2) (by omega)) (hD (i'+3) (by omega))
        (hD (i'+4) (by omega)) (hZ (i'+1)) (w (i'+1)) (ew (i'+1) hi) x (hh (i'+1)) (eh (i'+1) (by omega))
        (hh (i'+2)) (eh (i'+2) (by omega)) (hh (i'+3)) (eh (i'+3) (by omega))
      rw [this]; simp only [riseRd]; ring
  -- the derivative on each level
  have dz : ∀ i,i ≤ mm → ⟪(x : H),(w' i : H)⟫_ℝ=
      ((2*(i+1)+2).factorial:ℝ)*∑ t,h (i+1) t*((Eg (i+1) (symC (Y i) (hY i))).val t).re+
      (if i=0 then 0 else riseRd (ε:=ε) Eg A Z h (i-1)) := by
    intro i hi
    have p := pair_gram_k hν hg hε m (i+1) (by omega) (hD (i+1) (by omega)) (hZ' i) (w' i) (ew' i hi) x (hh (i+1))
      (eh (i+1) (by omega))
    rw [p]
    rcases i with _|i'
    · simp only [↓reduceIte,add_zero]
      rw [show symC (Z' 0) (hZ' 0)=symC (Y 0) (hY 0) from Subtype.ext (by funext s; simp [symC,cSlots,hY0])]
    · simp only [Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,riseRd]
      have hs : SlotSymmetric (Y (i'+1)+((n:ℝ)*ε) • slotRaise A (Z i')) := by rw [← hrec]; exact hZ' _
      have e1 : symC (Z' (i'+1)) (hZ' _)=symC (Y (i'+1)+((n:ℝ)*ε) • slotRaise A (Z i')) hs := by
        apply Subtype.ext; funext s; simp [symC,cSlots,hrec]
      rw [e1,symC_add_smul (hY _) (slot_raise_symmetric A (Z i')) _ hs,map_add,map_smul]
      have e2 := re_sum_lin (h (i'+2)) (Eg (i'+1+1) (symC (Y (i'+1)) (hY _))).val
        (Eg (i'+1+1) (symC (slotRaise A (Z i')) (slot_raise_symmetric A (Z i')))).val ((n:ℝ)*ε)
      simp only [Submodule.coe_add,Submodule.coe_smul_of_tower] at e2 ⊢
      rw [e2,mul_add]
      congr 1
      rw [mul_left_comm]; rfl
  -- sum and telescope
  have tel : ∀ N,N ≤ mm → ∑ i ∈ range (N+1),(⟪(x : H),(KP (2*(m+1)) (w i) : H)⟫_ℝ+⟪(x : H),(w' i : H)⟫_ℝ)=
      ∑ i ∈ range (N+1),levelRd (ε:=ε) Eg Qg A Z Y hZ hY h i-riseRd (ε:=ε) Eg A Z h N := by
    intro N
    induction N with
    | zero =>
        intro _
        rw [sum_range_one,sum_range_one,kp 0 (by omega),dz 0 (by omega)]
        simp only [levelRd,↓reduceIte,add_zero]; ring
    | succ N ih =>
        intro hN
        conv_lhs => rw [sum_range_succ]
        conv_rhs => rw [sum_range_succ]
        rw [ih (by omega),kp (N+1) hN,dz (N+1) hN]
        simp only [Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,levelRd]; ring
  exact tel mm le_rfl

end

end SlabHeat3D
