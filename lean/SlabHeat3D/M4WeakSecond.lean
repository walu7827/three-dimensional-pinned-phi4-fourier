import SlabHeat3D.M4WeakBound
import SlabHeat3D.M4Descent

/-!
# M4: the second bound of le:gr-weak, the pairing

growing.tex, le:gr-weak: "`|⟨x,O_j𝖢_jY⟩|≤n^{-1/2}e^{C(k+1)^5}‖Y‖_j` for every
tensor `Y` of degree `j`", proof: "For the second replace `O_j𝖢_j` by `LO_j`.
The neighbouring degrees are in `W` and are controlled by Lemma graded …".

The Lean test `y` (with `𝒦y` bounded) is the paper's `Θx`, and
`Θ𝖢_jΘ=𝖢_j^*` (the drift legs untransposed). So the pairing of the paper is
`⟨y,O_j𝖢_j^*Y'⟩`, `Y'=ΘY`. By the Gram pairing of le:graded
(`weak_second_pair`) it is `j!⟨Y',𝖢_j Re(Ex_j)⟩`, and `𝖢_jx_j=F-ε𝖱x_{j-2}-εP_jx_j`
with `F=𝖡_jx_j+ε𝖱x_{j-2}` of `slab_F_bound` (`second_raw`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem Tensor.inner_cSum {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ} (A : Matrix J J ℝ)
    (K L : Ten J j) : ⟪cSum A K,L⟫_ℝ=⟪K,cSum Aᵀ L⟫_ℝ := by
  simp only [cSum,ContinuousLinearMap.sum_apply,sum_inner,inner_sum,inner_legOp]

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

/-- A test grade reads `y` only through `Π_ly`. -/
theorem test_grade_pair (m : ℕ) (l : Fin (m+2)) (hl : 1 ≤ (l:ℕ)) (y : PS (2*(m+1))) {w : H}
    (hw : w ∈ gibbsNextGrade (n:=n) (M:=M) hν zero_le_one hε (2*((l:ℕ)-1))) :
    ⟪w,(y : H)⟫_ℝ=⟪w,((GR m l y : PS (2*(m+1))) : H)⟫_ℝ := by
  have wV : w ∈ PS (2*(m+1)) := polySpace_mono hν zero_le_one hε (show (l:ℕ) ≤ m+1 by omega)
    (by rw [show 2*(l:ℕ)=2*((l:ℕ)-1)+2 by omega]; exact hw.1)
  set w' : PS (2*(m+1)) := ⟨w,wV⟩
  have fix : GR m l w'=w' := by
    apply chainP_fix
    · show w' ∈ degChain hν zero_le_one hε (2*(m+1)) ((l:ℕ)+1)
      unfold degChain
      rw [if_neg (by omega)]
      show w ∈ PS (2*((l:ℕ)+1-1))
      rw [show 2*((l:ℕ)+1-1)=2*((l:ℕ)-1)+2 by omega]; exact hw.1
    · rw [Submodule.mem_orthogonal]
      intro z hz
      unfold degChain at hz
      rw [if_neg (by omega)] at hz
      rw [Submodule.coe_inner]
      exact hw.2 _ hz
  have e1 : ⟪w,(y : H)⟫_ℝ=⟪w',y⟫_ℝ := by rw [Submodule.coe_inner]
  have e2 : ⟪w,((GR m l y : PS (2*(m+1))) : H)⟫_ℝ=⟪w',GR m l y⟫_ℝ := by rw [Submodule.coe_inner]
  rw [e1,e2]
  have h3 := ContinuousLinearMap.adjoint_inner_left (GR m l) y w'
  rw [grV_adj,fix] at h3
  exact h3

include hs in
/-- **The Gram form of the pairing**: `⟨y,O_j𝖢_j^*Y⟩=j!⟨Y,𝖢_jRe(Ex_j)⟩`. -/
theorem weak_second_pair {i m : ℕ} (hm : i+3 ≤ m+1) (y : PS (2*(m+1)))
    {r : ℝ} {O₁ : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate U ν 1 ε r O₁ E Q)
    {a : SlotArray J (2*(i+1)+2)} (ha : SlotSymmetric a)
    (emid : (O U a).val=((GR m ⟨i+2,by omega⟩ y : PS (2*(m+1))) : H))
    (Y : Ten J (2*(i+1)+2)) :
    ⟪(O U (cSum (energyDriftMatrix U) Y).ofLp).val,(y : H)⟫_ℝ=
      ((2*(i+1)+2).factorial:ℝ)*⟪Y,cSum (energyDriftMatrix U)ᵀ
        (WithLp.toLp 2 fun t => ((E (symC a ha)).val t).re : Ten J (2*(i+1)+2))⟫_ℝ := by
  set Z : SlotArray J (2*(i+1)+2) := (cSum (energyDriftMatrix U) Y).ofLp with hZ
  set w : SlotArray J (2*(i+1)+2) := fun t => ((E (symC a ha)).val t).re with hwdef
  have hw : SlotSymmetric w := fun p t => by simp only [w]; rw [(E (symC a ha)).property p t]
  have hg : (O U Z).val ∈ gibbsNextGrade (n:=n) (M:=M) hν zero_le_one hε
      (2*(((⟨i+2,by omega⟩ : Fin (m+2)):ℕ)-1)) := (O U Z).property
  rw [test_grade_pair hν hε m ⟨i+2,by omega⟩ (by simp) y hg,← emid,
    ← slot_observable_sym hν zero_le_one hε U Z,
    real_gram_pair hν zero_le_one hε hD (slot_sym_symmetric Z) ha]
  congr 1
  have e := slot_pair_sym Z hw
  unfold slotPair at e
  rw [e,← inner_toLp]
  have : (WithLp.toLp 2 Z : Ten J (2*(i+1)+2))=cSum (energyDriftMatrix U) Y := by simp [Z]
  rw [this,inner_cSum]

include hs in
/-- **The pairing through the equation of `x_j`**: with `F=𝖡_jx_j+ε𝖱x_{j-2}`,
`|⟨y,O_j𝖢_j^*Y⟩|≤j!‖Y‖(‖F‖+ε‖𝖱x_{j-2}‖+ε‖P_jx_j‖+‖𝖢_j(Re Ex_j-x_j)‖)`. -/
theorem second_raw {i m : ℕ} (hm : i+3 ≤ m+1) (y : PS (2*(m+1)))
    {r : ℝ} {O₁ : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate U ν 1 ε r O₁ E Q)
    {a : SlotArray J (2*(i+1)+2)} (ha : SlotSymmetric a)
    (emid : (O U a).val=((GR m ⟨i+2,by omega⟩ y : PS (2*(m+1))) : H))
    (alo : SlotArray J (2*i+2)) (Y : Ten J (2*(i+1)+2)) :
    |⟪(O U (cSum (energyDriftMatrix U) Y).ofLp).val,(y : H)⟫_ℝ| ≤
      ((2*(i+1)+2).factorial:ℝ)*‖Y‖*(
        ‖bOp (fun l => energyPositionRow U⁻¹ l) (energyDriftMatrix U)ᵀ ε (WithLp.toLp 2 a)+
          ε • (WithLp.toLp 2 (slotRaise U⁻¹ alo) : Ten J (2*(i+1)+2))‖+
        ε*‖(WithLp.toLp 2 (slotRaise U⁻¹ alo) : Ten J (2*(i+1)+2))‖+
        ε*‖pOp (fun l => energyPositionRow U⁻¹ l) (energyDriftMatrix U)ᵀ (WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖+
        ‖cSum (energyDriftMatrix U)ᵀ ((WithLp.toLp 2 fun t => ((E (symC a ha)).val t).re : Ten J (2*(i+1)+2))-
          WithLp.toLp 2 a)‖) := by
  rw [weak_second_pair hν hε hs hm y hD ha emid Y]
  set A := (energyDriftMatrix U)ᵀ
  set aP := fun l => energyPositionRow U⁻¹ l
  set av : Ten J (2*(i+1)+2) := WithLp.toLp 2 a
  set wv : Ten J (2*(i+1)+2) := WithLp.toLp 2 fun t => ((E (symC a ha)).val t).re
  set Rv : Ten J (2*(i+1)+2) := WithLp.toLp 2 (slotRaise U⁻¹ alo)
  set F := bOp aP A ε av+ε • Rv
  have key : cSum A wv=F-ε • Rv-ε • pOp aP A av+cSum A (wv-av) := by
    simp only [F,bOp,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,map_sub]
    abel
  have hf : (0:ℝ) ≤ ((2*(i+1)+2).factorial:ℝ) := by positivity
  rw [abs_mul,abs_of_nonneg hf,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hf
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [key]
  have t1 := norm_add_le (F-ε • Rv-ε • pOp aP A av) (cSum A (wv-av))
  have t2 := norm_sub_le (F-ε • Rv) (ε • pOp aP A av)
  have t3 := norm_sub_le F (ε • Rv)
  rw [norm_smul,Real.norm_of_nonneg hε] at t2 t3
  linarith

/-- The constant of the second bound at index `i` (degree `2i+4`), for norms at most `X`
and `ε≤L/√n`. -/
def secK (ν L X r : ℝ) (i : ℕ) : ℝ :=
  2*(Real.sqrt (1+1/10)+
    L*((((2*i+3:ℕ):ℝ)+1)*((2*i+3:ℕ)+2)*((2*i+3:ℕ)+3)*(physRowConst ν^2*X))+
    L*(raiseCost ν (2*i+2+1)*Real.sqrt (((2*i+2+4).factorial:ℝ)/(2*i+2+2).factorial)*(X/10))+
    L*(X/10)+
    3*(ν^4/3)*L*((ν^4)⁻¹*(pairs (2*(i+1)+2)).card*((ν^4)⁻¹*(3*((pairs (2*(i+1)+2)).card*(2*legB ν*X)))))+
    L*(raiseCost ν (2*i+1)*X/10)+
    3*(ν^4/3)*L*((ν^4)⁻¹*(pairs (2*(i+1)+2)).card*(raiseCost ν (2*i+1)*X)))+
  L*(raiseCost ν (2*i+1)*X)+L*((ν^4)⁻¹*(3*((pairs (2*(i+1)+2)).card*(2*legB ν*X))))+
  ((2*(i+1)+2:ℕ):ℝ)*legB ν*(L*r*X)

set_option maxHeartbeats 1600000 in
include hs in
/-- **The second bound of le:gr-weak on the slab**, for the Lean test `y`:
`|⟨y,O_j𝖢_j^*Y⟩|≤j!‖Y‖n^{-1/2}K_i`. -/
theorem second_slab {i m : ℕ} (hn : 0<n) (hm : i+3 ≤ m+1) (y : PS (2*(m+1)))
    {r r₂ L X : ℝ} (hr : 0 ≤ r) (hr₂ : 0 ≤ r₂) (hL : 0 ≤ L) (hX : 0 ≤ X)
    {O₁ : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate U ν 1 ε r O₁ E Q)
    {O₂ : symmetricTensors J (2*(i+2)+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E₂ Q₂}
    (hD₂ : DiagonalGradeEstimate U ν 1 ε r₂ O₂ E₂ Q₂)
    (hεN : 6*(ε/ν^4)*(pairs (2*(i+1)+2)).card ≤ 1)
    (hεr : ε*r ≤ 1/10) (hεr₂ : ε*r₂ ≤ 1/10) (hε' : ε ≤ L/Real.sqrt n)
    {alo : SlotArray J (2*i+2)} (hlo : SlotSymmetric alo)
    (elo : (O U alo).val=((GR m ⟨i+1,by omega⟩ y : PS (2*(m+1))) : H))
    {a : SlotArray J (2*(i+1)+2)} (ha : SlotSymmetric a)
    (emid : (O U a).val=((GR m ⟨i+2,by omega⟩ y : PS (2*(m+1))) : H))
    {ahi : SlotArray J (2*(i+2)+2)} (hhi : SlotSymmetric ahi)
    (ehi : (O U ahi).val=((GR m ⟨i+3,by omega⟩ y : PS (2*(m+1))) : H))
    (nlo : ‖(WithLp.toLp 2 alo : Ten J (2*i+2))‖ ≤ X) (na : ‖(WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖ ≤ X)
    (nhi : ‖(WithLp.toLp 2 ahi : Ten J (2*(i+2)+2))‖ ≤ X)
    (hKy : ‖((GR m ⟨i+2,by omega⟩ (KG (m+1) y) : PS (2*(m+1))) : H)‖ ≤ 1)
    (Y : Ten J (2*(i+1)+2)) :
    |⟪(O U (cSum (energyDriftMatrix U) Y).ofLp).val,(y : H)⟫_ℝ| ≤
      ((2*(i+1)+2).factorial:ℝ)*‖Y‖*((Real.sqrt n)⁻¹*secK ν L X r i) := by
  have h0 := second_raw hν hε hs hm y hD ha emid alo Y
  refine h0.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hF := slab_F_bound hν zero_le_one hε hs hn m hm y hr hD hD₂ hεN hlo elo ha emid hhi ehi
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have sn : 0<Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  set s := (Real.sqrt n)⁻¹ with hsdef
  have s0 : 0 ≤ s := inv_nonneg.mpr sn.le
  have hns : (n:ℝ)⁻¹ ≤ s := by
    rw [hsdef,inv_le_inv₀ (by linarith) sn]
    calc Real.sqrt n ≤ Real.sqrt n*Real.sqrt n := le_mul_of_one_le_left sn.le (by
          rw [Real.one_le_sqrt]; exact hnr)
      _ = n := Real.mul_self_sqrt (by linarith)
  have hεs : ε ≤ L*s := by rw [hsdef,← div_eq_mul_inv]; exact hε'
  have he0 : ε ≤ ν^4/3 := by linarith
  have hLs : 0 ≤ L*s := mul_nonneg hL s0
  have hP0 : 0 ≤ physRowConst ν := physRowConst_nonneg ν
  have hlb : 0 ≤ legB ν := Real.sqrt_nonneg _
  set N := ((pairs (2*(i+1)+2)).card:ℝ) with hNdef
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hν4 : 0 < ν^4 := by positivity
  have hR1 : 0 ≤ raiseCost ν (2*i+1) := Real.sqrt_nonneg _
  set aP := fun l => energyPositionRow U⁻¹ l
  set A := (energyDriftMatrix U)ᵀ
  -- the pieces
  have i1 : Real.sqrt (1+ε*r)*‖((GR m ⟨i+2,by omega⟩ (KG (m+1) y) : PS (2*(m+1))) : MeasureTheory.Lp ℝ 2 (gibbs n M ν 1 ε))‖/n ≤
      s*Real.sqrt (1+1/10) := by
    have q1 : Real.sqrt (1+ε*r) ≤ Real.sqrt (1+1/10) := Real.sqrt_le_sqrt (by linarith)
    have q2 : ‖((GR m ⟨i+2,by omega⟩ (KG (m+1) y) : PS (2*(m+1))) : MeasureTheory.Lp ℝ 2 (gibbs n M ν 1 ε))‖*(n:ℝ)⁻¹ ≤ 1*s :=
      mul_le_mul hKy hns (inv_nonneg.mpr (by linarith)) zero_le_one
    calc _ = Real.sqrt (1+ε*r)*(‖((GR m ⟨i+2,by omega⟩ (KG (m+1) y) : PS (2*(m+1))) : MeasureTheory.Lp ℝ 2 (gibbs n M ν 1 ε))‖*(n:ℝ)⁻¹) := by
          ring
      _ ≤ Real.sqrt (1+1/10)*(1*s) := mul_le_mul q1 q2 (by positivity) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hread : ‖readL (firstThree (2*i+3)) (firstThree_inj (2*i+3)) (fun _ l => energyPositionRow U⁻¹ l)
      (WithLp.toLp 2 ahi : Ten J (2*i+3+3))‖ ≤ physRowConst ν^2*X :=
    (pos_read_le U (2*i+3) _).trans ((dRead_le_norm hν hε hs _).trans
      (mul_le_mul_of_nonneg_left (by exact nhi) (by positivity)))
  have hpoly : (0:ℝ) ≤ (((2*i+3:ℕ):ℝ)+1)*((2*i+3:ℕ)+2)*((2*i+3:ℕ)+3) := by positivity
  have i2 : ε*((((2*i+3:ℕ):ℝ)+1)*((2*i+3:ℕ)+2)*((2*i+3:ℕ)+3)*
      ‖readL (firstThree (2*i+3)) (firstThree_inj (2*i+3)) (fun _ l => energyPositionRow U⁻¹ l)
        (WithLp.toLp 2 ahi : Ten J (2*i+3+3))‖) ≤
      s*(L*((((2*i+3:ℕ):ℝ)+1)*((2*i+3:ℕ)+2)*((2*i+3:ℕ)+3)*(physRowConst ν^2*X))) := by
    have := mul_le_mul hεs (mul_le_mul_of_nonneg_left hread hpoly) (by positivity) hLs
    linarith
  have hRh : 0 ≤ raiseCost ν (2*i+2+1)*Real.sqrt (((2*i+2+4).factorial:ℝ)/(2*i+2+2).factorial) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have i3 : ε*(raiseCost ν (2*i+2+1)*Real.sqrt (((2*i+2+4).factorial:ℝ)/(2*i+2+2).factorial)*
      (ε*r₂*‖(WithLp.toLp 2 ahi : Ten J (2*(i+2)+2))‖)) ≤
      s*(L*(raiseCost ν (2*i+2+1)*Real.sqrt (((2*i+2+4).factorial:ℝ)/(2*i+2+2).factorial)*(X/10))) := by
    have q : ε*r₂*‖(WithLp.toLp 2 ahi : Ten J (2*(i+2)+2))‖ ≤ X/10 := by
      have := mul_le_mul hεr₂ nhi (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/10)
      linarith
    have := mul_le_mul hεs (mul_le_mul_of_nonneg_left q hRh) (by positivity) hLs
    linarith
  have i4 : ε^2*r*‖(WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖ ≤ s*(L*(X/10)) := by
    have q : ε*r*‖(WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖ ≤ X/10 := by
      have := mul_le_mul hεr na (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/10)
      linarith
    have := mul_le_mul hεs q (by positivity) hLs
    have e : ε^2*r*‖(WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖=ε*(ε*r*‖(WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖) := by ring
    linarith
  have hpB : ‖pOp aP A (WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖ ≤ (ν^4)⁻¹*(3*(N*(2*legB ν*X))) := by
    refine (slab_pOp_le hν zero_le_one hε hs _).trans ?_
    have hl := legC_le hν hs
    unfold legC at hl
    gcongr
  have hpB0 : 0 ≤ (ν^4)⁻¹*(3*(N*(2*legB ν*X))) := by positivity
  have hdS := fun {j : ℕ} (v : Ten J j) => slab_dSum_le hν zero_le_one hε hs v
  have i5 : 3*ε^2*‖dSum aP (pOp aP A (WithLp.toLp 2 a : Ten J (2*(i+1)+2)))‖ ≤
      s*(3*(ν^4/3)*L*((ν^4)⁻¹*N*((ν^4)⁻¹*(3*(N*(2*legB ν*X)))))) := by
    have q1 : ‖dSum aP (pOp aP A (WithLp.toLp 2 a : Ten J (2*(i+1)+2)))‖ ≤ (ν^4)⁻¹*N*((ν^4)⁻¹*(3*(N*(2*legB ν*X)))) :=
      (hdS _).trans (mul_le_mul_of_nonneg_left hpB (by positivity))
    have q2 : ε^2 ≤ (ν^4/3)*(L*s) := by
      have := mul_le_mul he0 hεs hε (by positivity); nlinarith
    have := mul_le_mul q2 q1 (norm_nonneg _) (by positivity)
    nlinarith
  have hRv : ‖(WithLp.toLp 2 (slotRaise U⁻¹ alo) : Ten J (2*(i+1)+2))‖ ≤ raiseCost ν (2*i+1)*X :=
    (slab_raise_le hν hε hs alo).trans (mul_le_mul_of_nonneg_left nlo hR1)
  have i6 : ε*(ε*r)*‖(WithLp.toLp 2 (slotRaise U⁻¹ alo) : Ten J (2*(i+1)+2))‖ ≤ s*(L*(raiseCost ν (2*i+1)*X/10)) := by
    have q : ε*r*‖(WithLp.toLp 2 (slotRaise U⁻¹ alo) : Ten J (2*(i+1)+2))‖ ≤ raiseCost ν (2*i+1)*X/10 := by
      have := mul_le_mul hεr hRv (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/10)
      linarith
    have := mul_le_mul hεs q (by positivity) hLs
    have e : ε*(ε*r)*‖(WithLp.toLp 2 (slotRaise U⁻¹ alo) : Ten J (2*(i+1)+2))‖=
      ε*(ε*r*‖(WithLp.toLp 2 (slotRaise U⁻¹ alo) : Ten J (2*(i+1)+2))‖) := by ring
    linarith
  have i7 : 3*ε^2*‖dSum aP (WithLp.toLp 2 (slotRaise U⁻¹ alo) : Ten J (2*(i+1)+2))‖ ≤
      s*(3*(ν^4/3)*L*((ν^4)⁻¹*N*(raiseCost ν (2*i+1)*X))) := by
    have q1 : ‖dSum aP (WithLp.toLp 2 (slotRaise U⁻¹ alo) : Ten J (2*(i+1)+2))‖ ≤ (ν^4)⁻¹*N*(raiseCost ν (2*i+1)*X) :=
      (hdS _).trans (mul_le_mul_of_nonneg_left hRv (by positivity))
    have q2 : ε^2 ≤ (ν^4/3)*(L*s) := by
      have := mul_le_mul he0 hεs hε (by positivity); nlinarith
    have := mul_le_mul q2 q1 (norm_nonneg _) (by positivity)
    nlinarith
  have t2 : ε*‖(WithLp.toLp 2 (slotRaise U⁻¹ alo) : Ten J (2*(i+1)+2))‖ ≤ s*(L*(raiseCost ν (2*i+1)*X)) := by
    have := mul_le_mul hεs hRv (norm_nonneg _) hLs
    linarith
  have t3 : ε*‖pOp aP A (WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖ ≤ s*(L*((ν^4)⁻¹*(3*(N*(2*legB ν*X))))) := by
    have := mul_le_mul hεs hpB (norm_nonneg _) hLs
    linarith
  -- the true-Gram correction on the drift
  have hwa : ‖(WithLp.toLp 2 fun t => ((E (symC a ha)).val t).re : Ten J (2*(i+1)+2))-WithLp.toLp 2 a‖ ≤
      ε*r*‖(WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖ := by
    refine (reVec_sub_le (fun t => (E (symC a ha)).val t) a).trans ?_
    have h2 := hD.near (symC a ha)
    have e : (symC a ha).val=fun t => (a t:ℂ) := rfl
    rw [e,cLength_ofReal] at h2
    exact h2
  have hcS : ∀ v : Ten J (2*(i+1)+2),‖cSum A v‖ ≤ ((2*(i+1)+2:ℕ):ℝ)*legB ν*‖v‖ := by
    intro v
    have hl := legC_le hν hs
    unfold legC at hl
    calc ‖cSum A v‖=‖∑ l,legOp A l v‖ := by simp [cSum]
      _ ≤ ∑ l : Fin (2*(i+1)+2),‖legOp A l v‖ := norm_sum_le _ _
      _ ≤ ∑ _l : Fin (2*(i+1)+2),legB ν*‖v‖ := sum_le_sum fun l _ =>
          (slab_leg_le hν zero_le_one hε hs l v).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
      _ = _ := by simp [sum_const,card_univ,Fintype.card_fin]; ring
  have t4 : ‖cSum A ((WithLp.toLp 2 fun t => ((E (symC a ha)).val t).re : Ten J (2*(i+1)+2))-WithLp.toLp 2 a)‖ ≤
      s*(((2*(i+1)+2:ℕ):ℝ)*legB ν*(L*r*X)) := by
    refine (hcS _).trans ?_
    have q : ε*r*‖(WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖ ≤ L*s*r*X := by
      have := mul_le_mul (mul_le_mul_of_nonneg_right hεs hr) na (norm_nonneg _) (by positivity)
      linarith
    exact (mul_le_mul_of_nonneg_left (hwa.trans q) (show (0:ℝ) ≤ ((2*(i+1)+2:ℕ):ℝ)*legB ν by positivity)).trans
      (le_of_eq (by ring))
  have hK : s*secK ν L X r i=2*(s*Real.sqrt (1+1/10)+
      s*(L*((((2*i+3:ℕ):ℝ)+1)*((2*i+3:ℕ)+2)*((2*i+3:ℕ)+3)*(physRowConst ν^2*X)))+
      s*(L*(raiseCost ν (2*i+2+1)*Real.sqrt (((2*i+2+4).factorial:ℝ)/(2*i+2+2).factorial)*(X/10)))+
      s*(L*(X/10))+
      s*(3*(ν^4/3)*L*((ν^4)⁻¹*N*((ν^4)⁻¹*(3*(N*(2*legB ν*X))))))+
      s*(L*(raiseCost ν (2*i+1)*X/10))+
      s*(3*(ν^4/3)*L*((ν^4)⁻¹*N*(raiseCost ν (2*i+1)*X))))+
      s*(L*(raiseCost ν (2*i+1)*X))+s*(L*((ν^4)⁻¹*(3*(N*(2*legB ν*X)))))+
      s*(((2*(i+1)+2:ℕ):ℝ)*legB ν*(L*r*X)) := by
    unfold secK; ring
  rw [hK]
  linarith

end

end SlabHeat3D
