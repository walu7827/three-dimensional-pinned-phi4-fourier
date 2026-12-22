import SlabHeat3D.M4WeakDegree

/-!
# M4: the constant `E_i` of one degree of le:gr-weak

growing.tex, proof of le:gr-weak: "`d_i(x)≤E_i[h^{-1/2}+ε+√h/n+ε√h d_{i+2}(x)]`".
For `h≤n` and `ε²n≤L²` the constants of `slab_weak_degree` are bounded
independently of `n`: the rate of `V^{(I)}` by `ε²h≤L²` (`restK_le`), the leg
constant by `3ε<ν⁴` (`legC_le`), and the true-Gram corrections `O(ε²)` by
`ε²≤L²/n`. With norms of the three coefficients and of `Π_i𝒦y` at most `X`
(`slab_weak_E`): `‖D_Ia‖≤E((√h)^{-1}+ε+√h/n+ε√h‖D_{123}a_hi‖)`, the descent read
by the equal-site position columns.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The bound of `legC` for `3ε<ν⁴`. -/
def legB (ν : ℝ) : ℝ := Real.sqrt (2*(2*ν^2+12)+8)

theorem legC_le {ν ε : ℝ} (hν : 0<ν) (hs : 3*ε<ν^4) : legC ν ε ≤ legB ν := by
  unfold legC legB stiffK
  apply Real.sqrt_le_sqrt
  have : 3*ε*(1/ν^2) ≤ ν^2 := by
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    have : ν^2*ν^2=ν^4 := by ring
    linarith
  linarith

/-- The bound of `grRate·h` for `ε²h≤L²`. -/
def rateB (ν L : ℝ) (N : ℕ) : ℝ := 2*(36*(L^2/ν^8)*N^2*legB ν)

/-- The bound of `restK`. -/
def restB (ν L : ℝ) (N : ℕ) : ℝ := Real.sqrt (2*Real.exp (rateB ν L N))

theorem rate_h_le {ν ε L h : ℝ} (hν : 0<ν) (hs : 3*ε<ν^4) (hεh : ε^2*h ≤ L^2) (N : ℕ) :
    grRate ν ε N*h ≤ rateB ν L N := by
  unfold grRate rateB
  have hl := legC_le hν hs
  have l0 : 0 ≤ legC ν ε := Real.sqrt_nonneg _
  have e : (ε/ν^4)^2*h=(ε^2*h)/ν^8 := by ring
  have : (ε/ν^4)^2*h ≤ L^2/ν^8 := by rw [e]; exact div_le_div_of_nonneg_right hεh (by positivity)
  calc 2*(36*(ε/ν^4)^2*N^2*legC ν ε)*h=2*(36*((ε/ν^4)^2*h)*N^2*legC ν ε) := by ring
    _ ≤ 2*(36*(L^2/ν^8)*N^2*legB ν) := by gcongr

theorem restK_le {ν ε L h : ℝ} (hν : 0<ν) (hs : 3*ε<ν^4) (hεh : ε^2*h ≤ L^2) {N N' : ℕ} (hN : N ≤ N')
    (hh : 0 ≤ h) : restK ν ε N h ≤ restB ν L N' := by
  refine (restK_mono (ν:=ν) (ε:=ε) hN hh).trans ?_
  unfold restK restB
  exact Real.sqrt_le_sqrt (by gcongr; exact rate_h_le hν hs hεh N')

/-- The bound of `C₁`. -/
def c1B (ν C L : ℝ) (N : ℕ) : ℝ :=
  restB ν L N^2*(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C))

/-- The bound of `K_r/ε`. -/
def krB (ν C L : ℝ) (N : ℕ) : ℝ := restB ν L N*(3*N*(pairQ ν C*(2*legB ν)))

/-- The bound of `riseC`. -/
def riseB (ν C L : ℝ) (N : ℕ) : ℝ :=
  (readC1 ν C+(2*(restB ν L N^2*readC1 ν C)+
    2*(9*L^2)*(restB ν L N*(13*(restB ν L N*(N*(2*pairQ ν C)))))^2))/2+13*(restB ν L N*meetR ν C)

section
variable {ν ε C L h : ℝ} (hν : 0<ν) (hε : 0 ≤ ε) (hs : 3*ε<ν^4) (hc : 0<C) (hεh : ε^2*h ≤ L^2) (hh : 0 ≤ h)
include hν hε hs hc hεh hh

theorem weakC1_le {N N' : ℕ} (hN : N ≤ N') : weakC1 ν ε C h N ≤ c1B ν C L N' := by
  unfold weakC1 c1B
  have := physRowConst_nonneg ν
  have := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have k := restK_le hν hs hεh hN hh
  have : 0 ≤ restK ν ε N h := Real.sqrt_nonneg _
  gcongr

theorem weakKr_le {N N' K : ℕ} (hN : N ≤ K) (hN' : N' ≤ K) : weakKr ν ε C h N N' ≤ ε*krB ν C L K := by
  unfold weakKr krB
  have hQ : 0 ≤ pairQ ν C := mul_nonneg (EulerSum.mixed_cost_pos (ν:=ν) hc).le (Real.sqrt_nonneg _)
  have k := restK_le hν hs hεh hN hh
  have l := legC_le hν hs
  have l0 : 0 ≤ legC ν ε := Real.sqrt_nonneg _
  have r0 : 0 ≤ restK ν ε N h := Real.sqrt_nonneg _
  have r1 : 0 ≤ restB ν L K := Real.sqrt_nonneg _
  have c : (N':ℝ) ≤ K := by exact_mod_cast hN'
  rw [abs_of_nonneg (by positivity : 0 ≤ ε*3)]
  calc restK ν ε N h*(ε*3*N'*(pairQ ν C*(2*legC ν ε)))=ε*(restK ν ε N h*(3*N'*(pairQ ν C*(2*legC ν ε)))) := by
        ring
    _ ≤ ε*(restB ν L K*(3*K*(pairQ ν C*(2*legB ν)))) := by gcongr

theorem riseC_le (N : ℕ) : riseC ν ε C h N ≤ riseB ν C L N := by
  unfold riseC riseB readC2
  have hQ : 0 ≤ pairQ ν C := mul_nonneg (EulerSum.mixed_cost_pos (ν:=ν) hc).le (Real.sqrt_nonneg _)
  have hR1 : 0 ≤ readC1 ν C := by
    unfold readC1; have := physRowConst_nonneg ν; have := (EulerSum.mixed_cost_pos (ν:=ν) hc).le; positivity
  have hmR : 0 ≤ meetR ν C := mul_nonneg (Real.sqrt_nonneg _) (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have k := restK_le hν hs hεh (le_refl N) hh
  have r0 : 0 ≤ restK ν ε N h := Real.sqrt_nonneg _
  have r1 : 0 ≤ restB ν L N := Real.sqrt_nonneg _
  have e : 2*h*(restK ν ε N h*(13*(restK ν ε N h*(abs (ε*3)*N*(2*pairQ ν C)))))^2=
      2*(9*(ε^2*h))*(restK ν ε N h*(13*(restK ν ε N h*(N*(2*pairQ ν C)))))^2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ ε*3)]; ring
  rw [e]
  gcongr

end

/-- The constant `E_i` of one degree. -/
def weakE (ν C L rb X : ℝ) (i : ℕ) : ℝ :=
  Real.sqrt (c1B ν C L (pairs (2*(i+1)+2)).card)*X+
  (13*krB ν C L (pairs (2*(i+1)+2)).card*X+(((2*i+1:ℕ):ℝ)+1)*riseB ν C L (pairs (2*(i+1)+2)).card*X)+
  Real.sqrt (c1B ν C L (pairs (2*(i+1)+2)).card)*(2*(Real.sqrt (1+ν^4*rb)*X+L^2*(
    raiseCost ν (2*i+2+1)*Real.sqrt (((2*i+2+4).factorial:ℝ)/(2*i+2+2).factorial)*rb*X+rb*X+
    3*((ν^4)⁻¹*(pairs (2*(i+1)+2)).card*((ν^4)⁻¹*(3*((pairs (2*(i+1)+2)).card*(2*legB ν*X)))))+
    rb*(raiseCost ν (2*i+1)*X)+3*((ν^4)⁻¹*(pairs (2*(i+1)+2)).card*(raiseCost ν (2*i+1)*X)))))+
  Real.sqrt (c1B ν C L (pairs (2*(i+1)+2)).card)*(2*((((2*i+3:ℕ):ℝ)+1)*((2*i+3:ℕ)+2)*((2*i+3:ℕ)+3)))

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "O" => slotObservable hν zero_le_one hε
local notation "H" => MeasureTheory.Lp ℝ 2 (gibbs n M ν 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) hν zero_le_one hε
local notation "KG" => kgV (n:=n) (M:=M) hν zero_le_one hε

/-- `‖𝖱a‖≤R‖a‖` in `ℓ²`, from `physical_raise_size`. -/
theorem slab_raise_le {d : ℕ} (a : SlotArray J (d+1)) :
    ‖(WithLp.toLp 2 (slotRaise U⁻¹ a) : Ten J (d+3))‖ ≤ raiseCost ν d*‖(WithLp.toLp 2 a : Ten J (d+1))‖ := by
  have h := physical_raise_size hν zero_le_one hε hs a
  have hV := slab_volume_pos (n:=n) (M:=M)
  have s1 : ∀ {k : ℕ} (a : SlotArray J k),slotSize (slabVolume n M) a=
      Real.sqrt ((k.factorial:ℝ)/slabVolume n M)*‖(WithLp.toLp 2 a : Ten J k)‖ := by
    intro k a
    rw [slotSize,slot_metric_self,← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 a : Ten J k)),
      ← Real.sqrt_mul (by positivity),norm_toLp_sq]
    congr 1; simp only [slotSq]; field_simp
  rw [s1,s1] at h
  have r0 : 0 ≤ raiseCost ν d := Real.sqrt_nonneg _
  have f1 : (0:ℝ)<(d+1).factorial := by positivity
  have q1 : Real.sqrt (((d+1).factorial:ℝ)/slabVolume n M) ≤ Real.sqrt (((d+3).factorial:ℝ)/slabVolume n M) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast Nat.factorial_le (by omega)) hV.le)
  have q0 : 0<Real.sqrt (((d+1).factorial:ℝ)/slabVolume n M) := Real.sqrt_pos.mpr (by positivity)
  have hb : Real.sqrt (((d+3).factorial:ℝ)/slabVolume n M)*‖(WithLp.toLp 2 (slotRaise U⁻¹ a) : Ten J (d+3))‖ ≤
      Real.sqrt (((d+3).factorial:ℝ)/slabVolume n M)*(raiseCost ν d*‖(WithLp.toLp 2 a : Ten J (d+1))‖) := by
    exact h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q1 (norm_nonneg _)) r0).trans
      (le_of_eq (by ring)))
  exact le_of_mul_le_mul_left hb (q0.trans_le q1)

set_option maxHeartbeats 3200000 in
/-- **`E_i` for one degree of le:gr-weak on the slab.** -/
theorem slab_weak_E {i : ℕ} (sl : Fin 3 → Fin (2*(i+1)+2)) (hsl : Injective sl) (dd : J) {C h : ℝ}
    (hc : 0<C) (hh : 0<h) (decay : ∀ u ∈ Set.Icc (0:ℝ) h,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k))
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
    ‖readL sl hsl (fun k i => offCol U (p k) (τ k) i) (WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖ ≤
      weakE ν C L rb X i*((Real.sqrt h)⁻¹+ε+Real.sqrt h/n+ε*Real.sqrt h*
        ‖readL (firstThree (2*i+3)) (firstThree_inj (2*i+3)) (fun _ l => energyPositionRow U⁻¹ l)
          (WithLp.toLp 2 ahi : Ten J (2*i+3+3))‖) := by
  have H0 := slab_weak_degree hν hε hs sl hsl dd hc hh decay p τ hτ hn m hm y hr hD hD₂ hεN hlo elo ha emid
    hhi ehi
  set Nj := (pairs (2*(i+1)+2)).card with hNj
  set D := ‖readL (firstThree (2*i+3)) (firstThree_inj (2*i+3)) (fun _ l => energyPositionRow U⁻¹ l)
          (WithLp.toLp 2 ahi : Ten J (2*i+3+3))‖
  set Na := ‖(WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖
  set Nlo := ‖(WithLp.toLp 2 alo : Ten J (2*i+2))‖
  set Nhi := ‖(WithLp.toLp 2 ahi : Ten J (2*(i+2)+2))‖
  set G := ‖((GR m ⟨i+2,by omega⟩ (KG (m+1) y) : PS (2*(m+1))) : H)‖
  set Dp := ‖dSum (fun l => energyPositionRow U⁻¹ l)
          (pOp (fun l => energyPositionRow U⁻¹ l) (energyDriftMatrix U)ᵀ (WithLp.toLp 2 a : Ten J (2*(i+1)+2)))‖
  set Nr := ‖(WithLp.toLp 2 (slotRaise U⁻¹ alo) : Ten J (2*(i+1)+2))‖
  set Dr := ‖dSum (fun l => energyPositionRow U⁻¹ l) (WithLp.toLp 2 (slotRaise U⁻¹ alo) : Ten J (2*(i+1)+2))‖
  set c3 : ℝ := (((2*i+3:ℕ):ℝ)+1)*((2*i+3:ℕ)+2)*((2*i+3:ℕ)+3)
  set Kad := raiseCost ν (2*i+2+1)*Real.sqrt (((2*i+2+4).factorial:ℝ)/(2*i+2+2).factorial)
  set cc : ℝ := ((2*i+1:ℕ):ℝ)+1
  set C₁ := weakC1 ν ε C h (offPairs sl).card
  set sh := Real.sqrt h
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hεh : ε^2*h ≤ L^2 := le_trans (mul_le_mul_of_nonneg_left hhn (sq_nonneg _)) hεn
  have hoff : (offPairs sl).card ≤ Nj := card_le_card (offPairs_sub sl)
  have hoff' : (pairs (2*(i+1)+2) \ offPairs sl).card ≤ Nj := card_le_card sdiff_subset
  -- the leaves
  have l1 : C₁ ≤ c1B ν C L Nj := weakC1_le hν hε hs hc hεh hh.le hoff
  have l2 : weakKr ν ε C h (offPairs sl).card (pairs (2*(i+1)+2) \ offPairs sl).card ≤ ε*krB ν C L Nj :=
    weakKr_le hν hε hs hc hεh hh.le hoff hoff'
  have l3 : riseC ν ε C h Nj ≤ riseB ν C L Nj := riseC_le hν hε hs hc hεh hh.le Nj
  have l4 : ε^2 ≤ L^2/n := by rw [le_div_iff₀ hnr]; exact hεn
  have l5 : Real.sqrt (1+ε*r) ≤ Real.sqrt (1+ν^4*rb) := by
    apply Real.sqrt_le_sqrt
    have : ε ≤ ν^4 := by linarith
    have : ε*r ≤ ν^4*rb := mul_le_mul this hrb hr (by positivity)
    linarith
  have lR : Nr ≤ raiseCost ν (2*i+1)*X :=
    (slab_raise_le hν hε hs (d:=2*i+1) alo).trans (mul_le_mul_of_nonneg_left hlo1 (Real.sqrt_nonneg _))
  have lDr : Dr ≤ (ν^4)⁻¹*Nj*(raiseCost ν (2*i+1)*X) :=
    (slab_dSum_le hν zero_le_one hε hs _).trans (mul_le_mul_of_nonneg_left lR (by positivity))
  have lDp : Dp ≤ (ν^4)⁻¹*Nj*((ν^4)⁻¹*(3*(Nj*(2*legB ν*X)))) := by
    refine (slab_dSum_le hν zero_le_one hε hs _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (slab_pOp_le hν zero_le_one hε hs _).trans ?_
    have l := legC_le hν hs (ε:=ε)
    unfold legC at l
    have : 0 ≤ legB ν := Real.sqrt_nonneg _
    gcongr
  have hc1 : 0 ≤ c1B ν C L Nj := by
    unfold c1B; have := physRowConst_nonneg ν; have := (EulerSum.mixed_cost_pos (ν:=ν) hc).le; positivity
  have hQ : 0 ≤ pairQ ν C := mul_nonneg (EulerSum.mixed_cost_pos (ν:=ν) hc).le (Real.sqrt_nonneg _)
  have hkr : 0 ≤ krB ν C L Nj := by
    unfold krB; have : 0 ≤ legB ν := Real.sqrt_nonneg _; have : 0 ≤ restB ν L Nj := Real.sqrt_nonneg _
    positivity
  have hrB : 0 ≤ riseB ν C L Nj :=
    (riseC_nonneg (ν:=ν) (ε:=ε) hc hh.le Nj).trans l3
  have hKad : 0 ≤ Kad := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hrc : 0 ≤ raiseCost ν (2*i+1) := Real.sqrt_nonneg _
  have hlb : 0 ≤ legB ν := Real.sqrt_nonneg _
  have hrb0 : 0 ≤ rb := hr.trans hrb
  have hsh : 0 ≤ sh := Real.sqrt_nonneg _
  have hD0 : 0 ≤ D := norm_nonneg _
  -- normalise the `ε²` terms
  have H1 : ‖readL sl hsl (fun k i => offCol U (p k) (τ k) i) (WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖ ≤
      sh⁻¹*Real.sqrt C₁*Na+sh*Real.sqrt C₁*(2*(Real.sqrt (1+ε*r)*G/n+ε*(c3*D)+
        ε^2*(Kad*r₂*Nhi)+ε^2*(r*Na)+ε^2*(3*Dp)+ε^2*(r*Nr)+ε^2*(3*Dr)))+
      13*weakKr ν ε C h (offPairs sl).card (pairs (2*(i+1)+2) \ offPairs sl).card*Na+ε*cc*riseC ν ε C h Nj*Nlo :=
    H0.trans (le_of_eq (by ring))
  have H2 : ‖readL sl hsl (fun k i => offCol U (p k) (τ k) i) (WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖ ≤
      sh⁻¹*Real.sqrt (c1B ν C L Nj)*X+sh*Real.sqrt (c1B ν C L Nj)*(2*(Real.sqrt (1+ν^4*rb)*X/n+ε*(c3*D)+
        L^2/n*(Kad*rb*X)+L^2/n*(rb*X)+L^2/n*(3*((ν^4)⁻¹*Nj*((ν^4)⁻¹*(3*(Nj*(2*legB ν*X))))))+
        L^2/n*(rb*(raiseCost ν (2*i+1)*X))+L^2/n*(3*((ν^4)⁻¹*Nj*(raiseCost ν (2*i+1)*X)))))+
      13*(ε*krB ν C L Nj)*X+ε*cc*riseB ν C L Nj*X := by
    refine H1.trans ?_
    gcongr
  refine H2.trans ?_
  have hcc : 0 ≤ cc := by show (0:ℝ) ≤ ((2*i+1:ℕ):ℝ)+1; positivity
  have hc3 : 0 ≤ c3 := by show (0:ℝ) ≤ (((2*i+3:ℕ):ℝ)+1)*((2*i+3:ℕ)+2)*((2*i+3:ℕ)+3); positivity
  have S0 : 0 ≤ Kad*rb*X+rb*X+3*((ν^4)⁻¹*Nj*((ν^4)⁻¹*(3*(Nj*(2*legB ν*X)))))+rb*(raiseCost ν (2*i+1)*X)+3*((ν^4)⁻¹*Nj*(raiseCost ν (2*i+1)*X)) := by
    have a1 := mul_nonneg (mul_nonneg hKad hrb0) hX
    have a2 := mul_nonneg hrb0 hX
    have a3 : 0 ≤ 2*legB ν*X := mul_nonneg (mul_nonneg (by norm_num) hlb) hX
    have a4 : 0 ≤ raiseCost ν (2*i+1)*X := mul_nonneg hrc hX
    have p1 : 0 ≤ (ν^4)⁻¹*(Nj:ℝ) := by positivity
    have a5 : 0 ≤ 3*((ν^4)⁻¹*Nj*((ν^4)⁻¹*(3*(Nj*(2*legB ν*X))))) := by
      have b1 : 0 ≤ (Nj:ℝ)*(2*legB ν*X) := mul_nonneg (Nat.cast_nonneg _) a3
      have b2 : 0 ≤ (ν^4)⁻¹*(3*((Nj:ℝ)*(2*legB ν*X))) := mul_nonneg (by positivity) (mul_nonneg (by norm_num) b1)
      exact mul_nonneg (by norm_num) (mul_nonneg p1 b2)
    have a6 := mul_nonneg hrb0 a4
    have a7 : 0 ≤ 3*((ν^4)⁻¹*Nj*(raiseCost ν (2*i+1)*X)) := mul_nonneg (by norm_num) (mul_nonneg p1 a4)
    linarith
  have e1 : 0 ≤ Real.sqrt (c1B ν C L Nj)*X := mul_nonneg (Real.sqrt_nonneg _) hX
  have e2 : 0 ≤ (13*krB ν C L Nj*X+cc*riseB ν C L Nj*X) :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hkr) hX) (mul_nonneg (mul_nonneg hcc hrB) hX)
  have e3 : 0 ≤ Real.sqrt (c1B ν C L Nj)*(2*(Real.sqrt (1+ν^4*rb)*X+L^2*(Kad*rb*X+rb*X+3*((ν^4)⁻¹*Nj*((ν^4)⁻¹*(3*(Nj*(2*legB ν*X)))))+rb*(raiseCost ν (2*i+1)*X)+3*((ν^4)⁻¹*Nj*(raiseCost ν (2*i+1)*X))))) := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hX) (mul_nonneg (sq_nonneg L) S0)))
  have e4 : 0 ≤ Real.sqrt (c1B ν C L Nj)*(2*c3) := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hc3)
  have hW : weakE ν C L rb X i=Real.sqrt (c1B ν C L Nj)*X+(13*krB ν C L Nj*X+cc*riseB ν C L Nj*X)+Real.sqrt (c1B ν C L Nj)*(2*(Real.sqrt (1+ν^4*rb)*X+L^2*(Kad*rb*X+rb*X+3*((ν^4)⁻¹*Nj*((ν^4)⁻¹*(3*(Nj*(2*legB ν*X)))))+rb*(raiseCost ν (2*i+1)*X)+3*((ν^4)⁻¹*Nj*(raiseCost ν (2*i+1)*X)))))+Real.sqrt (c1B ν C L Nj)*(2*c3) := rfl
  have t1 : 0 ≤ sh⁻¹ := inv_nonneg.mpr hsh
  have t3 : 0 ≤ sh/n := div_nonneg hsh hnr.le
  have t4 : 0 ≤ ε*sh*D := mul_nonneg (mul_nonneg hε hsh) hD0
  rw [hW]
  calc _ = (Real.sqrt (c1B ν C L Nj)*X)*sh⁻¹+(13*krB ν C L Nj*X+cc*riseB ν C L Nj*X)*ε+(Real.sqrt (c1B ν C L Nj)*(2*(Real.sqrt (1+ν^4*rb)*X+L^2*(Kad*rb*X+rb*X+3*((ν^4)⁻¹*Nj*((ν^4)⁻¹*(3*(Nj*(2*legB ν*X)))))+rb*(raiseCost ν (2*i+1)*X)+3*((ν^4)⁻¹*Nj*(raiseCost ν (2*i+1)*X))))))*(sh/n)+(Real.sqrt (c1B ν C L Nj)*(2*c3))*(ε*sh*D) := by ring
    _ ≤ _ := by
      nlinarith [mul_nonneg e1 hε,mul_nonneg e1 t3,mul_nonneg e1 t4,mul_nonneg e2 t1,mul_nonneg e2 t3,
        mul_nonneg e2 t4,mul_nonneg e3 t1,mul_nonneg e3 hε,mul_nonneg e3 t4,mul_nonneg e4 t1,
        mul_nonneg e4 hε,mul_nonneg e4 t3]

end

end SlabHeat3D
