import SlabHeat3D.M4GradedIdentity
import SlabHeat3D.M4GrVSlab

/-!
# M4: from the graded identity to the bound on `F_i`

growing.tex, le:gr-weak: "`𝖡_ix_i=-ε𝖱_{i-2}x_{i-2}+F_i`,
`‖F_i‖_i≤E_i(n^{-1}+εd_{i+2}(x))`". This file turns `graded_identity` into a
norm bound. Real slot arrays are read as tensors in `Ten J j` with the `ℓ²` norm.
-/

namespace SlabHeat3D
open Finset MeasureTheory Tensor SlabHeat3D.FiniteMin
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexConjugate InnerProductSpace Matrix

section general
variable {X : Type*} [Fintype X]

/-- The real part of complex coefficients, as an `ℓ²` vector. -/
def reVec (Z : X → ℂ) : EuclideanSpace ℝ X := WithLp.toLp 2 fun t => (Z t).re

theorem inner_toLp (a b : X → ℝ) :
    ⟪(WithLp.toLp 2 a : EuclideanSpace ℝ X),WithLp.toLp 2 b⟫_ℝ=∑ t,a t*b t := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
  exact sum_congr rfl fun t _ => mul_comm _ _

theorem norm_toLp_sq (a : X → ℝ) : ‖(WithLp.toLp 2 a : EuclideanSpace ℝ X)‖^2=∑ t,a t^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_toLp]; simp only [sq]

theorem cLength_ofReal (a : X → ℝ) : cLength (fun t => (a t:ℂ))=‖(WithLp.toLp 2 a : EuclideanSpace ℝ X)‖ := by
  rw [cLength,cMass,← Real.sqrt_sq (norm_nonneg _),norm_toLp_sq]
  congr 1; refine sum_congr rfl fun t _ => ?_
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem reVec_sub_le (Z : X → ℂ) (y : X → ℝ) :
    ‖reVec Z-WithLp.toLp 2 y‖≤cLength (fun t => Z t-(y t:ℂ)) := by
  rw [cLength,← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [← WithLp.toLp_sub,norm_toLp_sq,cMass]
  refine sum_le_sum fun t _ => ?_
  have : (Z t).re-y t=(Z t-(y t:ℂ)).re := by simp
  simp only [Pi.sub_apply,reVec]
  rw [this,← Complex.sq_norm_sub_sq_im]
  nlinarith [sq_nonneg (Z t-(y t:ℂ)).im]

end general

section chain
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {U : ℕ → Submodule ℝ V}

theorem chainP_fix (i : ℕ) {x : V} (h1 : x ∈ U (i+1)) (h0 : x ∈ (U i)ᗮ) : chainP U i x=x := by
  simp only [chainP,chainQ,ContinuousLinearMap.sub_apply,Submodule.starProjection_eq_self_iff.mpr h1,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr h0,sub_zero]

end chain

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
local notation "KG" => kgV (n:=n) (M:=M) hν hg he

set_option maxHeartbeats 800000 in
/-- A test grade reads `𝒦y` only through the grade `Π_l` of the cut-back `𝒦y`. -/
theorem test_inner_grade (m : ℕ) (l : Fin (m+2)) (hl : 1 ≤ (l:ℕ)) (y : PS (2*(m+1))) {w : H}
    (hw : w ∈ gibbsNextGrade (n:=n) (M:=M) hν hg he (2*((l:ℕ)-1))) :
    ⟪w,(KP (2*(m+1)) y : H)⟫_ℝ=⟪w,((GR m l (KG (m+1) y) : PS (2*(m+1))) : H)⟫_ℝ := by
  have wV : w ∈ PS (2*(m+1)) := polySpace_mono hν hg he (show (l:ℕ) ≤ m+1 by omega)
    (by rw [show 2*(l:ℕ)=2*((l:ℕ)-1)+2 by omega]; exact hw.1)
  set w' : PS (2*(m+1)) := ⟨w,wV⟩
  have fix : GR m l w'=w' := by
    apply chainP_fix
    · show w' ∈ degChain hν hg he (2*(m+1)) ((l:ℕ)+1)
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
  have e0 : KG (m+1) y=(PS (2*(m+1))).orthogonalProjection (KP (2*(m+1)) y : H) := by
    simp only [kgV,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_comp,Function.comp_apply,
      Submodule.coe_subtype,ContinuousLinearMap.coe_coe]
  have e1 : ⟪w,(KP (2*(m+1)) y : H)⟫_ℝ=⟪w',KG (m+1) y⟫_ℝ := by
    rw [e0,Submodule.inner_orthogonalProjection_eq_of_mem_left w']
  have e2 : ⟪w,((GR m l (KG (m+1) y) : PS (2*(m+1))) : H)⟫_ℝ=⟪w',GR m l (KG (m+1) y)⟫_ℝ := by
    rw [Submodule.coe_inner]
  rw [e1,e2]
  have h3 := ContinuousLinearMap.adjoint_inner_left (GR m l) (KG (m+1) y) w'
  rw [grV_adj,fix] at h3
  exact h3

/-- `‖Re E K‖≤(1+εr)‖K‖` for a real symmetric `K`, from `near`. -/
theorem re_near_le {k : ℕ} {U : Matrix I I ℝ} {r : ℝ}
    {O₁ : symmetricTensors J (k+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate U ν g ε r O₁ E Q) {a : SlotArray J (k+1)} (ha : SlotSymmetric a) :
    ‖(WithLp.toLp 2 (fun t => ((E (symC a ha)).val t).re) : EuclideanSpace ℝ (Fin (k+1) → J))‖ ≤
      (1+ε*r)*‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin (k+1) → J))‖ := by
  have h1 := reVec_sub_le (fun t => (E (symC a ha)).val t) a
  have h2 := hD.near (symC a ha)
  have e : (symC a ha).val=fun t => (a t:ℂ) := rfl
  rw [e,cLength_ofReal] at h2
  have h3 : cLength (fun t => (E (symC a ha)).val t-(a t:ℂ))=cLength ((E (symC a ha)).val-(fun t => (a t:ℂ))) := rfl
  rw [h3] at h1
  have := norm_sub_norm_le (reVec fun t => (E (symC a ha)).val t) (WithLp.toLp 2 a)
  change ‖reVec fun t => (E (symC a ha)).val t‖ ≤ _
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **The graded bound.** With `X=E(Qa)+εE(𝖱a_lo)` the test `h=Re X` in the graded identity
gives `‖Re X‖≤√(1+εr)‖Π_{i+2}𝒦y‖/n+ε‖𝖱^*Re E₂a_hi‖`. -/
theorem graded_re_bound (hn : 0<n) (m : ℕ) (hm : i+3 ≤ m+1) (y : PS (2*(m+1)))
    {U A : Matrix I I ℝ} (inv : A*U=1) {r r₂ : ℝ} (hr : 0 ≤ r)
    {O₁ : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate U ν g ε r O₁ E Q)
    {O₂ : symmetricTensors J (2*(i+2)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E₂ Q₂}
    (hD₂ : DiagonalGradeEstimate U ν g ε r₂ O₂ E₂ Q₂)
    {alo : SlotArray J (2*i+2)} (hlo : SlotSymmetric alo)
    (elo : (O U alo).val=((GR m ⟨i+1,by omega⟩ y : PS (2*(m+1))) : H))
    {a : SlotArray J (2*(i+1)+2)} (ha : SlotSymmetric a)
    (emid : (O U a).val=((GR m ⟨i+2,by omega⟩ y : PS (2*(m+1))) : H))
    {ahi : SlotArray J (2*(i+2)+2)} (hhi : SlotSymmetric ahi)
    (ehi : (O U ahi).val=((GR m ⟨i+3,by omega⟩ y : PS (2*(m+1))) : H)) :
    ‖(WithLp.toLp 2 (fun t => ((E (Q (symC a ha))).val t+(ε:ℂ)*
        (E (symC (slotRaise A alo) (slot_raise_symmetric A alo))).val t).re) :
        EuclideanSpace ℝ (Fin (2*(i+1)+2) → J))‖ ≤
      Real.sqrt (1+ε*r)*‖((GR m ⟨i+2,by omega⟩ (KG (m+1) y) : PS (2*(m+1))) : H)‖/n+
      ε*‖(WithLp.toLp 2 (slotAdjoint A (fun t => ((E₂ (symC ahi hhi)).val t).re)) :
        EuclideanSpace ℝ (Fin (2*(i+1)+2) → J))‖ := by
  set Z1 := E (Q (symC a ha))
  set Z2 := E (symC (slotRaise A alo) (slot_raise_symmetric A alo))
  set Z3 := E₂ (symC ahi hhi)
  set h : SlotArray J (2*(i+1)+2) := fun t => (Z1.val t+(ε:ℂ)*Z2.val t).re with hdef
  have hh : SlotSymmetric h := fun p t => by
    simp only [h]; rw [Z1.property p t,Z2.property p t]
  set w : SlotArray J (2*(i+2)+2) := fun t => (Z3.val t).re
  have hw : SlotSymmetric w := fun p t => by simp only [w]; rw [Z3.property p t]
  have id := graded_identity hν hg he hn m hm y inv hD hD₂ hh hlo elo ha emid hhi ehi
  have split : ∑ t,h t*(Z1.val t).re+ε*∑ t,h t*(Z2.val t).re=∑ t,h t*h t := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    have : h t=(Z1.val t).re+ε*(Z2.val t).re := by simp [h]
    rw [this]; ring
  have desc := slot_metric_adjoint A 1 hh hw
  simp only [slotMetric,slotPair,div_one] at desc
  set F := ((2*(i+1)+2).factorial:ℝ)
  have hF : 1 ≤ F := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  set P := ‖((GR m ⟨i+2,by omega⟩ (KG (m+1) y) : PS (2*(m+1))) : H)‖
  set hn' := ‖(WithLp.toLp 2 h : EuclideanSpace ℝ (Fin (2*(i+1)+2) → J))‖
  set D := ‖(WithLp.toLp 2 (slotAdjoint A w) : EuclideanSpace ℝ (Fin (2*(i+1)+2) → J))‖
  have hS : ∑ t,h t*h t=hn'^2 := by rw [norm_toLp_sq]; simp only [sq]
  have hAd : |∑ t,h t*slotAdjoint A w t| ≤ hn'*D := by
    rw [← inner_toLp]; exact abs_real_inner_le_norm _ _
  -- the test against `𝒦y`
  have hO : ‖(O U h).val‖^2 ≤ F*(1+ε*r)*hn'^2 := by
    rw [← real_inner_self_eq_norm_sq,real_gram_pair hν hg he hD hh hh,← inner_toLp]
    have c1 := real_inner_le_norm (WithLp.toLp 2 h : EuclideanSpace ℝ (Fin (2*(i+1)+2) → J))
      (WithLp.toLp 2 fun t => ((E (symC h hh)).val t).re)
    have c2 := re_near_le hD hh
    have : 0 ≤ hn' := norm_nonneg _
    calc F*_ ≤ F*(hn'*((1+ε*r)*hn')) := by gcongr; exact c1.trans (by gcongr)
      _=_ := by ring
  have hO' : ‖(O U h).val‖ ≤ Real.sqrt F*Real.sqrt (1+ε*r)*hn' := by
    rw [← Real.sqrt_mul (by linarith),← Real.sqrt_sq (norm_nonneg _)]
    calc Real.sqrt (‖(O U h).val‖^2) ≤ Real.sqrt (F*(1+ε*r)*hn'^2) := Real.sqrt_le_sqrt hO
      _=_ := by rw [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  have hK : |⟪(O U h).val,(KP (2*(m+1)) y : H)⟫_ℝ| ≤ Real.sqrt F*Real.sqrt (1+ε*r)*hn'*P := by
    have hw' : (O U h).val ∈ gibbsNextGrade (n:=n) (M:=M) hν hg he (2*(((⟨i+2,by omega⟩ : Fin (m+2)):ℕ)-1)) :=
      (O U h).property
    have t := test_inner_grade hν hg he m ⟨i+2,by omega⟩ (by simp) y hw'
    rw [t]
    have c := abs_real_inner_le_norm (O U h).val ((GR m ⟨i+2,by omega⟩ (KG (m+1) y) : PS (2*(m+1))) : H)
    have c2 : ‖(O U h).val‖*P ≤ Real.sqrt F*Real.sqrt (1+ε*r)*hn'*P :=
      mul_le_mul_of_nonneg_right hO' (norm_nonneg _)
    linarith
  have eq : (n:ℝ)*F*hn'^2=-⟪(O U h).val,(KP (2*(m+1)) y : H)⟫_ℝ+n*ε*F*∑ t,h t*slotAdjoint A w t := by
    rw [← hS,← split,id]
    linear_combination (n:ℝ)*ε*desc
  have hn0 : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hsF : Real.sqrt F ≤ F := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h0 : 0 ≤ hn' := norm_nonneg _
  have hP : 0 ≤ P := norm_nonneg _
  have hq : 0 ≤ Real.sqrt (1+ε*r) := Real.sqrt_nonneg _
  have hD0 : 0 ≤ D := norm_nonneg _
  have key : (n:ℝ)*F*hn'^2 ≤ hn'*((n:ℝ)*F*(Real.sqrt (1+ε*r)*P/n+ε*D)) := by
    have a1 := neg_le_abs ⟪(O U h).val,(KP (2*(m+1)) y : H)⟫_ℝ
    have a2 := (le_abs_self (∑ t,h t*slotAdjoint A w t)).trans hAd
    have a3 : Real.sqrt F*Real.sqrt (1+ε*r)*hn'*P ≤ F*Real.sqrt (1+ε*r)*hn'*P := by gcongr
    have e2 : (n:ℝ)*F*(Real.sqrt (1+ε*r)*P/n+ε*D)=F*Real.sqrt (1+ε*r)*P+n*ε*F*D := by
      field_simp
    rw [eq,e2]
    have : (n:ℝ)*ε*F*∑ t,h t*slotAdjoint A w t ≤ n*ε*F*(hn'*D) :=
      mul_le_mul_of_nonneg_left a2 (by positivity)
    nlinarith
  rcases h0.eq_or_lt with z|z
  · rw [← z]; positivity
  · have pos : 0 < (n:ℝ)*F*hn' := by positivity
    show hn' ≤ Real.sqrt (1+ε*r)*P/n+ε*D
    have k2 : (n:ℝ)*F*hn'*hn' ≤ (n:ℝ)*F*hn'*(Real.sqrt (1+ε*r)*P/n+ε*D) := by
      have : (n:ℝ)*F*hn'*hn'=(n:ℝ)*F*hn'^2 := by ring
      rw [this]; refine key.trans (le_of_eq ?_); ring
    exact le_of_mul_le_mul_left k2 pos

theorem symC_cTen {d : ℕ} (a : SlotArray J (d+1)) (ha : SlotSymmetric a) :
    (symC a ha).val=cTen (WithLp.toLp 2 a : Ten J (d+1)) := rfl

/-- `‖Re Z-K‖≤cLength(Z-K)` with `K` a real tensor. -/
theorem reVec_sub_ten {d : ℕ} (Z : (Fin d → J) → ℂ) (K : Ten J d) :
    ‖reVec Z-K‖≤cLength (Z-cTen K) := reVec_sub_le Z K.ofLp

set_option maxHeartbeats 1600000 in
/-- **le:gr-weak's `F_i`, before inverting `M`.** With `aP` the position rows of
`U⁻¹` and `A_T` the transposed drift, `M(𝖡a+ε𝖱a_lo)` is `Re X` of
`graded_re_bound` up to the first-line, `near` and `3ε²∑𝖣` remainders. -/
theorem graded_M_bound (hn : 0<n) (m : ℕ) (hm : i+3 ≤ m+1) (y : PS (2*(m+1)))
    {U A : Matrix I I ℝ} (inv : A*U=1) {r r₂ : ℝ} (hr : 0 ≤ r)
    {O₁ : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate U ν g ε r O₁ E Q)
    {O₂ : symmetricTensors J (2*(i+2)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E₂ Q₂}
    (hD₂ : DiagonalGradeEstimate U ν g ε r₂ O₂ E₂ Q₂)
    {alo : SlotArray J (2*i+2)} (hlo : SlotSymmetric alo)
    (elo : (O U alo).val=((GR m ⟨i+1,by omega⟩ y : PS (2*(m+1))) : H))
    {a : SlotArray J (2*(i+1)+2)} (ha : SlotSymmetric a)
    (emid : (O U a).val=((GR m ⟨i+2,by omega⟩ y : PS (2*(m+1))) : H))
    {ahi : SlotArray J (2*(i+2)+2)} (hhi : SlotSymmetric ahi)
    (ehi : (O U ahi).val=((GR m ⟨i+3,by omega⟩ y : PS (2*(m+1))) : H)) :
    ‖mOp (fun l => energyPositionRow U⁻¹ l) ε
        (bOp (fun l => energyPositionRow U⁻¹ l) (energyDriftMatrix U)ᵀ ε (WithLp.toLp 2 a)+
          ε • (WithLp.toLp 2 (slotRaise A alo) : Ten J (2*(i+1)+2)))‖ ≤
      Real.sqrt (1+ε*r)*‖((GR m ⟨i+2,by omega⟩ (KG (m+1) y) : PS (2*(m+1))) : H)‖/n+
      ε*‖(WithLp.toLp 2 (slotAdjoint A (fun t => ((E₂ (symC ahi hhi)).val t).re)) :
        EuclideanSpace ℝ (Fin (2*(i+1)+2) → J))‖+
      ε^2*r*‖(WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖+
      3*ε^2*‖dSum (fun l => energyPositionRow U⁻¹ l)
        (pOp (fun l => energyPositionRow U⁻¹ l) (energyDriftMatrix U)ᵀ (WithLp.toLp 2 a : Ten J (2*(i+1)+2)))‖+
      ε*(ε*r)*‖(WithLp.toLp 2 (slotRaise A alo) : Ten J (2*(i+1)+2))‖+
      3*ε^2*‖dSum (fun l => energyPositionRow U⁻¹ l) (WithLp.toLp 2 (slotRaise A alo) : Ten J (2*(i+1)+2))‖ := by
  have base := graded_re_bound hν hg he hn m hm y inv hr hD hD₂ hlo elo ha emid hhi ehi
  set aP : I → J → ℝ := fun l => energyPositionRow U⁻¹ l
  set AT := (energyDriftMatrix U)ᵀ
  set Ka : Ten J (2*(i+1)+2) := WithLp.toLp 2 a
  set Kr : Ten J (2*(i+1)+2) := WithLp.toLp 2 (slotRaise A alo)
  set Z1 := E (Q (symC a ha))
  set Z2 := E (symC (slotRaise A alo) (slot_raise_symmetric A alo))
  set Dt := mOp aP ε (bOp aP AT ε Ka)+(3*ε^2) • dSum aP (pOp aP AT Ka)
  have eX : (WithLp.toLp 2 (fun t => (Z1.val t+(ε:ℂ)*Z2.val t).re) : EuclideanSpace ℝ (Fin (2*(i+1)+2) → J))=
      reVec Z1.val+ε • reVec Z2.val := by
    ext t; simp [reVec]
  rw [eX] at base
  have split : mOp aP ε (bOp aP AT ε Ka+ε • Kr)=(reVec Z1.val+ε • reVec Z2.val)+
      ((Dt-reVec Z1.val)+ε • (Kr-reVec Z2.val)-(3*ε^2) • dSum aP (pOp aP AT Ka)-(3*ε^2) • dSum aP Kr) := by
    simp only [Dt,mOp,map_add,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smul_apply,smul_sub,smul_smul]
    module
  -- the first line
  have f1 : ‖Dt-reVec Z1.val‖≤ε^2*r*‖Ka‖ := by
    rw [norm_sub_rev]
    refine (reVec_sub_ten Z1.val Dt).trans ?_
    have e : cTen Dt=diagonalDriftApprox U U⁻¹ ε (symC a ha).val := by
      funext t; rw [symC_cTen,diagonalDriftApprox_ten]
    rw [e]
    refine (hD.first (symC a ha)).trans (le_of_eq ?_)
    rw [symC_cTen]; congr 1; exact cLength_ofReal a
  -- `near` on the rise
  have f2 : ‖Kr-reVec Z2.val‖≤ε*r*‖Kr‖ := by
    rw [norm_sub_rev]
    refine (reVec_sub_ten Z2.val Kr).trans ?_
    refine (hD.near _).trans (le_of_eq ?_)
    rw [symC_cTen]; congr 1; exact cLength_ofReal _
  rw [split]
  have t1 := norm_add_le (reVec Z1.val+ε • reVec Z2.val)
    ((Dt-reVec Z1.val)+ε • (Kr-reVec Z2.val)-(3*ε^2) • dSum aP (pOp aP AT Ka)-(3*ε^2) • dSum aP Kr)
  have t2 := norm_sub_le ((Dt-reVec Z1.val)+ε • (Kr-reVec Z2.val)-(3*ε^2) • dSum aP (pOp aP AT Ka))
    ((3*ε^2) • dSum aP Kr)
  have t3 := norm_sub_le ((Dt-reVec Z1.val)+ε • (Kr-reVec Z2.val)) ((3*ε^2) • dSum aP (pOp aP AT Ka))
  have t4 := norm_add_le (Dt-reVec Z1.val) (ε • (Kr-reVec Z2.val))
  have n1 : ‖ε • (Kr-reVec Z2.val)‖=ε*‖Kr-reVec Z2.val‖ := by rw [norm_smul,Real.norm_of_nonneg he]
  have n2 : ‖(3*ε^2) • dSum aP (pOp aP AT Ka)‖=3*ε^2*‖dSum aP (pOp aP AT Ka)‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have n3 : ‖(3*ε^2) • dSum aP Kr‖=3*ε^2*‖dSum aP Kr‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have f2' : ε*‖Kr-reVec Z2.val‖ ≤ ε*(ε*r*‖Kr‖) := mul_le_mul_of_nonneg_left f2 he
  have : ε*(ε*r*‖Kr‖)=ε*(ε*r)*‖Kr‖ := by ring
  linarith

section slab
variable (hs : 3*ε<ν^4)
local notation "Uh" => hartreeEnergyRoot n M hν hg he hs

theorem dSum_scale {j : ℕ} (s : ℝ) (a : I → J → ℝ) :
    dSum (j:=j) (fun i c => s*a i c)=(s^4) • dSum a := by
  simp only [dSum,pairD_scale,← smul_sum]

theorem pOp_scale {j : ℕ} (s : ℝ) (a : I → J → ℝ) (B : Matrix J J ℝ) :
    pOp (j:=j) (fun i c => s*a i c) B=(s^4) • pOp a B := by
  simp only [pOp,pairD_scale,ContinuousLinearMap.smul_comp,← smul_sum,smul_smul,mul_comm]

theorem slab_rows : (fun i => energyPositionRow Uh⁻¹ i)=
    fun i c => ν⁻¹*slabReading hν hg he hs i c := by
  funext i c; simp only [slabReading,← mul_assoc,inv_mul_cancel₀ hν.ne',one_mul]

/-- `‖∑𝖣_{ab}y‖≤ν^{-4}N‖y‖` for the slab readings. -/
theorem slab_dSum_le {j : ℕ} (y : Ten J j) :
    ‖dSum (fun i => energyPositionRow Uh⁻¹ i) y‖ ≤ (ν^4)⁻¹*(pairs j).card*‖y‖ := by
  rw [slab_rows hν hg he hs,dSum_scale,ContinuousLinearMap.smul_apply,norm_smul,inv_pow,
    Real.norm_of_nonneg (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (dSum_norm_le (Sum.inl (0,(0,0)))
    (slabReading_bessel hν hg he hs) y) (by positivity)

/-- One transposed drift leg, `c₀=√(2K+8)`. -/
theorem slab_leg_le {j : ℕ} (r : Fin j) (y : Ten J j) :
    ‖legOp (energyDriftMatrix Uh)ᵀ r y‖ ≤ Real.sqrt (2*stiffK ν g ε+8)*‖y‖ := by
  have hK : 0 ≤ 2*stiffK ν g ε+8 := by unfold stiffK; positivity
  refine norm_legOp_le _ r (Real.sqrt_nonneg _) (fun q => ?_) y
  rw [Real.sq_sqrt hK]
  have := driftT_sq_le hν hg he hs q
  simpa [Matrix.mulVec,dotProduct] using this

theorem slab_pOp_le {j : ℕ} (y : Ten J j) :
    ‖pOp (fun i => energyPositionRow Uh⁻¹ i) (energyDriftMatrix Uh)ᵀ y‖ ≤
      (ν^4)⁻¹*(3*((pairs j).card*(2*Real.sqrt (2*stiffK ν g ε+8)*‖y‖))) := by
  rw [slab_rows hν hg he hs,pOp_scale,ContinuousLinearMap.smul_apply,norm_smul,inv_pow,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pOp_norm_le _ (Sum.inl (0,(0,0)))
    (slabReading_bessel hν hg he hs) (slab_leg_le hν hg he hs) y) (by positivity)

/-- **Inverting `M=I-3ε∑𝖣`**: `‖y‖≤2‖My‖` when `6(ε/ν⁴)N≤1`. -/
theorem slab_mOp_inv {j : ℕ} (hεN : 6*(ε/ν^4)*(pairs j).card ≤ 1) (y : Ten J j) :
    ‖y‖ ≤ 2*‖mOp (fun i => energyPositionRow Uh⁻¹ i) ε y‖ := by
  have hd := slab_dSum_le hν hg he hs y
  have e : mOp (fun i => energyPositionRow Uh⁻¹ i) ε y=y-(3*ε) • dSum (fun i => energyPositionRow Uh⁻¹ i) y := by
    simp [mOp]
  rw [e]
  have t := norm_sub_norm_le y ((3*ε) • dSum (fun i => energyPositionRow Uh⁻¹ i) y)
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at t
  have hν4 : 0<ν^4 := by positivity
  have k : 3*ε*((ν^4)⁻¹*(pairs j).card*‖y‖) ≤ ‖y‖/2 := by
    have : 3*ε*((ν^4)⁻¹*(pairs j).card*‖y‖)=(6*(ε/ν^4)*(pairs j).card)*‖y‖/2 := by
      field_simp; ring
    rw [this]; gcongr
    have := norm_nonneg y
    nlinarith
  have : 3*ε*‖dSum (fun i => energyPositionRow Uh⁻¹ i) y‖ ≤ 3*ε*((ν^4)⁻¹*(pairs j).card*‖y‖) :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  linarith

end slab

end

end SlabHeat3D
