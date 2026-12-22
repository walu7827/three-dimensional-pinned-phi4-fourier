import SlabHeat3D.M4WeakE

/-!
# M4: the reading `d_j` and one degree of le:gr-weak for it

growing.tex, before le:gr-V: "Let `d_j(x)` be the largest norm of such a
reading of `x_j`, over all choices of slots, components and offsets."
`dRead U K` is the largest norm of `D_IK` over injective slots `I`, components
`p` and partial injections `τ` of the sites (the offsets): `read_le_dRead`,
`dRead_le`; the equal-site position reading of the descent is one of them
(`pos_read_le`). With `slab_weak_E` this gives the inequality of the proof
(`slab_weak_d`): `d_i≤E_i[h^{-1/2}+ε+√h/n+ε√h d_{i+2}]`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem riseB_nonneg {ν C L : ℝ} (hν : 0<ν) (hc : 0<C) (N : ℕ) : 0 ≤ riseB ν C L N := by
  have h0 : ((0:ℝ))^2*0 ≤ L^2 := by nlinarith [sq_nonneg L]
  have h4 : 3*(0:ℝ)<ν^4 := by have := pow_pos hν 4; linarith
  exact (riseC_nonneg (ν:=ν) (ε:=0) (h:=0) hc le_rfl N).trans (riseC_le hν le_rfl h4 hc h0 le_rfl N)

theorem weakE_nonneg {ν C L rb X : ℝ} (hν : 0<ν) (hc : 0<C) (hX : 0 ≤ X) (hrb : 0 ≤ rb) (i : ℕ) :
    0 ≤ weakE ν C L rb X i := by
  set Nj := (pairs (2*(i+1)+2)).card
  have hQ : 0 ≤ pairQ ν C := mul_nonneg (EulerSum.mixed_cost_pos (ν:=ν) hc).le (Real.sqrt_nonneg _)
  have hlb : 0 ≤ legB ν := Real.sqrt_nonneg _
  have hkr : 0 ≤ krB ν C L Nj := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num)
    (Nat.cast_nonneg _)) (mul_nonneg hQ (mul_nonneg (by norm_num) hlb)))
  have hrB := riseB_nonneg (L:=L) hν hc Nj
  have hKad : 0 ≤ raiseCost ν (2*i+2+1)*Real.sqrt (((2*i+2+4).factorial:ℝ)/(2*i+2+2).factorial) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hrc : 0 ≤ raiseCost ν (2*i+1) := Real.sqrt_nonneg _
  have a1 := mul_nonneg (mul_nonneg hKad hrb) hX
  have a2 := mul_nonneg hrb hX
  have a3 : 0 ≤ 2*legB ν*X := mul_nonneg (mul_nonneg (by norm_num) hlb) hX
  have a4 : 0 ≤ raiseCost ν (2*i+1)*X := mul_nonneg hrc hX
  have p1 : 0 ≤ (ν^4)⁻¹*(Nj:ℝ) := by positivity
  have a5 : 0 ≤ 3*((ν^4)⁻¹*Nj*((ν^4)⁻¹*(3*(Nj*(2*legB ν*X))))) := by
    have b1 : 0 ≤ (Nj:ℝ)*(2*legB ν*X) := mul_nonneg (Nat.cast_nonneg _) a3
    have b2 : 0 ≤ (ν^4)⁻¹*(3*((Nj:ℝ)*(2*legB ν*X))) := mul_nonneg (by positivity) (mul_nonneg (by norm_num) b1)
    exact mul_nonneg (by norm_num) (mul_nonneg p1 b2)
  have a6 := mul_nonneg hrb a4
  have a7 : 0 ≤ 3*((ν^4)⁻¹*Nj*(raiseCost ν (2*i+1)*X)) := mul_nonneg (by norm_num) (mul_nonneg p1 a4)
  have hcc : (0:ℝ) ≤ ((2*i+1:ℕ):ℝ)+1 := by positivity
  have hc3 : (0:ℝ) ≤ (((2*i+3:ℕ):ℝ)+1)*((2*i+3:ℕ)+2)*((2*i+3:ℕ)+3) := by positivity
  have s0 := Real.sqrt_nonneg (c1B ν C L Nj)
  have s1 := Real.sqrt_nonneg (1+ν^4*rb)
  unfold weakE
  have q1 := mul_nonneg s0 hX
  have q2 := add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 13) hkr) hX) (mul_nonneg (mul_nonneg hcc hrB) hX)
  have q3 : 0 ≤ Real.sqrt (1+ν^4*rb)*X+L^2*(raiseCost ν (2*i+2+1)*Real.sqrt (((2*i+2+4).factorial:ℝ)/
      (2*i+2+2).factorial)*rb*X+rb*X+3*((ν^4)⁻¹*Nj*((ν^4)⁻¹*(3*(Nj*(2*legB ν*X)))))+
      rb*(raiseCost ν (2*i+1)*X)+3*((ν^4)⁻¹*Nj*(raiseCost ν (2*i+1)*X))) :=
    add_nonneg (mul_nonneg s1 hX) (mul_nonneg (sq_nonneg L) (by linarith))
  have q4 := mul_nonneg s0 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) q3)
  have q5 := mul_nonneg s0 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc3)
  linarith

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

open Classical in
/-- **`d_j`**: the largest norm of a three-leg reading of `K`, over the slots,
the components and the offsets (partial injections of the sites). -/
def dRead (B : Matrix I I ℝ) {j : ℕ} (K : Ten J j) : ℝ :=
  ⨆ q : (Fin 3 → Fin j) × (Fin 3 → Bool) × (Fin 3 → I → Option I),
    if h : Injective q.1 ∧ ∀ k,OptInj (q.2.2 k) then
      ‖readL q.1 h.1 (fun k i => offCol B (q.2.1 k) (q.2.2 k) i) K‖ else 0

theorem read_le_dRead (B : Matrix I I ℝ) {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) (p : Fin 3 → Bool)
    (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k)) (K : Ten J j) :
    ‖readL sl hsl (fun k i => offCol B (p k) (τ k) i) K‖ ≤ dRead B K := by
  classical
  refine le_trans (le_of_eq ?_) (le_ciSup (Finite.bddAbove_range _) (sl,p,τ))
  rw [dif_pos (show Injective sl ∧ ∀ k,OptInj (τ k) from ⟨hsl,hτ⟩)]

theorem dRead_le (B : Matrix I I ℝ) {j : ℕ} (K : Ten J j) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (sl : Fin 3 → Fin j) (hsl : Injective sl) (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I),
      (∀ k,OptInj (τ k)) → ‖readL sl hsl (fun k i => offCol B (p k) (τ k) i) K‖ ≤ b) :
    dRead B K ≤ b := by
  classical
  refine Real.iSup_le (fun q => ?_) hb
  split_ifs with hq
  · exact h _ hq.1 _ _ hq.2
  · exact hb

theorem dRead_nonneg (B : Matrix I I ℝ) {j : ℕ} (K : Ten J j) : 0 ≤ dRead B K := by
  classical
  exact Real.iSup_nonneg fun q => by split_ifs <;> simp

/-- The equal-site position reading of the descent is one of the readings. -/
theorem pos_read_le (B : Matrix I I ℝ) (d : ℕ) (K : Ten J (d+3)) :
    ‖readL (firstThree d) (firstThree_inj d) (fun _ l => energyPositionRow B⁻¹ l) K‖ ≤ dRead B K := by
  have e : (fun (_ : Fin 3) (l : I) => energyPositionRow B⁻¹ l)=
      fun k i => offCol B ((fun _ => false) k) ((fun _ l => some l) k) i := by
    funext k i; simp only [offCol,position_site_row]
  rw [e]
  exact read_le_dRead B _ _ _ _ (fun _ => optInj_some) K

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "O" => slotObservable hν zero_le_one hε
local notation "H" => MeasureTheory.Lp ℝ 2 (gibbs n M ν 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) hν zero_le_one hε
local notation "KG" => kgV (n:=n) (M:=M) hν zero_le_one hε

/-- **One degree of le:gr-weak for `d_j`**:
`d_i(x)≤E_i[h^{-1/2}+ε+√h/n+ε√h d_{i+2}(x)]`. -/
theorem slab_weak_d {i : ℕ} {C h : ℝ}
    (hc : 0<C) (hh : 0<h) (decay : ∀ u ∈ Set.Icc (0:ℝ) h,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hn : 0<n) (m : ℕ) (hm : i+3 ≤ m+1) (y : PS (2*(m+1)))
    {r r₂ rb : ℝ} (hr : 0 ≤ r) (hr₂ : 0 ≤ r₂) (hrb : r ≤ rb) (hrb₂ : r₂ ≤ rb)
    {O₁ : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate U ν 1 ε r O₁ E Q)
    {O₂ : symmetricTensors J (2*(i+2)+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E₂ Q₂}
    (hD₂ : DiagonalGradeEstimate U ν 1 ε r₂ O₂ E₂ Q₂)
    (hεN : 6*(ε/ν^4)*(pairs (2*(i+1)+2)).card ≤ 1)
    {alo : SlotArray J (2*i+2)} (hlo : SlotSymmetric alo)
    (elo : (O U alo).val=((GR m ⟨i+1,by omega⟩ y : PS (2*(m+1))) : H))
    {a : SlotArray J (2*(i+1)+2)} (ha : SlotSymmetric a)
    (emid : (O U a).val=((GR m ⟨i+2,by omega⟩ y : PS (2*(m+1))) : H))
    {ahi : SlotArray J (2*(i+2)+2)} (hhi : SlotSymmetric ahi)
    (ehi : (O U ahi).val=((GR m ⟨i+3,by omega⟩ y : PS (2*(m+1))) : H))
    {L X : ℝ} (hX : 0 ≤ X) (hεn : ε^2*n ≤ L^2) (hhn : h ≤ n)
    (ha1 : ‖(WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖ ≤ X) (hlo1 : ‖(WithLp.toLp 2 alo : Ten J (2*i+2))‖ ≤ X)
    (hhi1 : ‖(WithLp.toLp 2 ahi : Ten J (2*(i+2)+2))‖ ≤ X)
    (hK1 : ‖((GR m ⟨i+2,by omega⟩ (KG (m+1) y) : PS (2*(m+1))) : H)‖ ≤ X) :
    dRead U (WithLp.toLp 2 a : Ten J (2*(i+1)+2)) ≤
      weakE ν C L rb X i*((Real.sqrt h)⁻¹+ε+Real.sqrt h/n+ε*Real.sqrt h*
        dRead U (WithLp.toLp 2 ahi : Ten J (2*(i+2)+2))) := by
  have hE := weakE_nonneg (L:=L) hν hc hX (hr.trans hrb) i
  have hD0 := dRead_nonneg U (WithLp.toLp 2 ahi : Ten J (2*(i+2)+2))
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hsh := Real.sqrt_nonneg h
  have hpos : 0 ≤ (Real.sqrt h)⁻¹+ε+Real.sqrt h/n+ε*Real.sqrt h*
      dRead U (WithLp.toLp 2 ahi : Ten J (2*(i+2)+2)) := by positivity
  refine dRead_le U _ (mul_nonneg hE hpos) fun sl hsl p τ hτ => ?_
  have h1 := slab_weak_E hν hε hs sl hsl (Sum.inl (0,default)) hc hh decay p τ hτ hn m hm y hr hr₂ hrb hrb₂
    hD hD₂ hεN hlo elo ha emid hhi ehi hX hεn hhn ha1 hlo1 hhi1 hK1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hE)
  have := pos_read_le U (2*i+3) (WithLp.toLp 2 ahi : Ten J (2*i+3+3))
  have : ε*Real.sqrt h*‖readL (firstThree (2*i+3)) (firstThree_inj (2*i+3)) (fun _ l => energyPositionRow U⁻¹ l)
      (WithLp.toLp 2 ahi : Ten J (2*i+3+3))‖ ≤ ε*Real.sqrt h*dRead U (WithLp.toLp 2 ahi : Ten J (2*(i+2)+2)) :=
    mul_le_mul_of_nonneg_left this (mul_nonneg hε hsh)
  linarith

end

end SlabHeat3D
