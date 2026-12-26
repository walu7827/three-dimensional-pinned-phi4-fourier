import SlabHeat3D.M4FirstGrade
import SlabHeat3D.M4ResSplit
import SlabHeat3D.M4GramSeq
import SlabHeat3D.M4SlabCoarseSeq

/-!
# M4: the lowest test grade along the sequence

Read-back item 1: the descent of level zero, read by the quadratic test grade, minus the term
`χb_0\,2!⟨h_0,E_2D_nC⟩` left by `trial_dF` (`lvL … 0-Q_0` in `residual_abs_le`).

* `first_grade_t`: `first_grade` with the Gram operator of grade one expanded to second order,
  `E_4=1-3ε\mathcal G+O(ε^2ρ)` (`taylor` of `DiagonalGradeEstimate`), in place of `E_4=1+O(ερ)`.
  The first order costs `nε^2ρ‖Z_0‖`, which is only bounded; the second order leaves the two-leg
  term `3ε\,nε\,4!⟨\mathcal Rh_0,\mathcal GZ_0⟩`, read through the readings of `Z_0` as in `gram_rd_le`,
  and `nε^3ρ‖Z_0‖`.
* `zTTr0_split`: the summed level zero is `nε` times the window `l=0`, `duh(χ𝖱_2C)`, plus the
  insertions `l\ge1`.
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin Matrix Tensor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M

section taylor
variable {ν g ε : ℝ}

/-- The Gram operator moves a real reading by `-3ε` times the two-leg reading, up to `ε^2r`. -/
theorem gram_taylor_pair {k : ℕ} {W : Matrix I I ℝ} {r : ℝ}
    {O' : symmetricTensors J (k+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate W ν g ε r O' E Q) (h : (Fin (k+1) → J) → ℝ)
    (K : symmetricTensors J (k+1)) :
    |∑ t,h t*((E K).val t).re-∑ t,h t*(K.val t).re+3*ε*∑ t,h t*((allPairs W⁻¹ K.val) t).re| ≤
      Real.sqrt (∑ t,h t^2)*(ε^2*r*cLength K.val) := by
  have eq : ∑ t,h t*((E K).val t).re-∑ t,h t*(K.val t).re+3*ε*∑ t,h t*((allPairs W⁻¹ K.val) t).re=
      ∑ t,h t*(((E K).val-K.val+(3*(ε:ℂ)) • allPairs W⁻¹ K.val) t).re := by
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.add_re,Complex.sub_re,
      Complex.mul_re]
    norm_num; ring
  rw [eq]
  exact (EulerSum.re_pair_le h _).trans (mul_le_mul_of_nonneg_left (hD.taylor K) (Real.sqrt_nonneg _))

end taylor

omit [NeZero M] in
theorem symC_congr {d : ℕ} {a b : SlotArray J (d+1)} (e : a=b) (ha : SlotSymmetric a) (hb : SlotSymmetric b) :
    symC a ha=symC b hb := by subst e; rfl

section first
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M one_pos zero_le_one hε hs)

/-- **The lowest grade with the second-order Gram operator** (`first_grade`, `E_4` by `taylor`). -/
theorem first_grade_t (hn : 0<n) {χ χ' : ℝ → ℝ} (hχ : ∀ x,HasDerivAt χ (χ' x) x) (hχ' : Continuous χ')
    {L0 L1 sd K B r ρ0 ρ1 β : ℝ} (hL0 : ∀ x,|χ x| ≤ L0) (hL1 : ∀ x,|χ' x| ≤ L1) (hsd : 0 ≤ sd) (hK : 0 ≤ K)
    (hB : 1 ≤ B) (hr : 0 ≤ r) (hrB : r ≤ B)
    {O₂ : symmetricTensors J (2*0+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E₂ Q₂}
    (hD0 : DiagonalGradeEstimate U 1 1 ε ρ0 O₂ E₂ Q₂)
    {O₄ : symmetricTensors J (2*(0+1)+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E₄ Q₄}
    (hD1 : DiagonalGradeEstimate U 1 1 ε ρ1 O₄ E₄ Q₄)
    (X C : Matrix J J ℝ) (hX : ∀ a b,X a b=X b a)
    (tail : ∀ a b,0 ≤ a → a ≤ b → b ≤ B*n → |∫ t in a..b,dnP hε hs X C t| ≤ K*(1+a)^(-((1:ℝ)/6)))
    (Zr : Ten J 4) (hβ : ‖((n:ℝ)*ε) • descL U⁻¹ 1 Zr‖ ≤ β)
    (h00 : SlotSymmetric (duh ((n:ℝ) • cSum (j:=4) (D)ᵀ-sd • 1) (fun u => χ u • r2T U⁻¹ C) r).ofLp)
    (hZ : SlotSymmetric (((n:ℝ)*ε) • duh ((n:ℝ) • cSum (j:=4) (D)ᵀ-sd • 1) (fun u => χ u • r2T U⁻¹ C) r+Zr).ofLp)
    (hDn : SlotSymmetric (matSlot (physicalFourthReturn one_pos zero_le_one hε hs C))) :
    |(n:ℝ)*ε*(((2*(0+1)+2).factorial:ℝ)*∑ t,slotRaise U⁻¹ (matSlot X) t*
        ((E₄ (symC _ hZ)).val t).re)-
      χ r*((n:ℝ)*ε^2*(((2*0+2).factorial:ℝ)*∑ t,matSlot X t*((E₂ (symC _ hDn)).val t).re))| ≤
      |(n:ℝ)*ε| *(24*(3*ε*|∑ t,slotRaise U⁻¹ (matSlot X) t*((allPairs U⁻¹ (symC _ hZ).val) t).re|+
        Real.sqrt (∑ t,slotRaise U⁻¹ (matSlot X) t^2)*(ε^2*ρ1*cLength (symC _ hZ).val)))+
      ((n:ℝ)*ε)^2*((6/5*((L1+sd*L0)/n*K)*(1+n*r)^((5:ℝ)/6)+L0*K*(1+n*min r 1)^(-((1:ℝ)/6)))/n)+
      2*(β*‖(WithLp.toLp 2 (matSlot X) : Ten J 2)‖)+
      |χ r*((n:ℝ)*ε^2)| *(2*(Real.sqrt (∑ t,matSlot X t^2)*(ε*ρ0*cLength (symC _ hDn).val))) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  set A := (n:ℝ) • cSum (j:=4) (D)ᵀ-sd • 1
  set Z00 := duh A (fun u => χ u • r2T U⁻¹ C) r
  set sR := slotRaise U⁻¹ (matSlot X)
  set Dn := physicalFourthReturn one_pos zero_le_one hε hs C
  have f4 : ((2*(0+1)+2).factorial:ℝ)=24 := by norm_num [Nat.factorial]
  have f2 : ((2*0+2).factorial:ℝ)=2 := by norm_num [Nat.factorial]
  rw [f4,f2]
  -- `E_4=1-3ε𝒢+O(ε^2ρ)`
  have g1 := gram_taylor_pair hD1 sR (symC _ hZ)
  simp only [re_symC] at g1
  -- `E_2-1`
  have g0 := gram_near_pair hD0 (matSlot X) (symC _ hDn)
  simp only [re_symC] at g0
  have sp : ∑ t,sR t*(((n:ℝ)*ε) • Z00+Zr).ofLp t=((n:ℝ)*ε)*slotPair sR Z00.ofLp+∑ t,sR t*Zr.ofLp t := by
    simp only [WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,
      slotPair,mul_sum]
    congr 1; exact sum_congr rfl fun _ _ => by ring
  have rp := raise_pair U⁻¹ hX h00
  have l0 := level0_dn hε hs hn hχ hχ' hL0 hL1 hsd hK hB hr hrB X C hX (r2T U⁻¹ C) (toF_r2T U⁻¹ C) tail
  have e00 : 24*slotPair sR Z00.ofLp=fourthTensorPair (energyR2 U⁻¹ X) (toF Z00) := by
    rw [rp]; simp only [fourthTensorPair,toF_apply]; norm_num [Nat.factorial]
  have rd := raise_desc U⁻¹ X Zr
  have cs : |((n:ℝ)*ε)*inner ℝ (descL U⁻¹ 1 Zr) (WithLp.toLp 2 (matSlot X) : Ten J 2)| ≤
      β*‖(WithLp.toLp 2 (matSlot X) : Ten J 2)‖ := by
    rw [← real_inner_smul_left]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))
  have qp : quadraticTensorPair X Dn=2*∑ t,matSlot X t*matSlot Dn t := by
    rw [matSlot_pair]; simp [quadraticTensorPair,Nat.factorial]
  set G4 := ∑ t,sR t*((E₄ (symC _ hZ)).val t).re
  set G2 := ∑ t,matSlot X t*((E₂ (symC _ hDn)).val t).re
  set P4 := ∑ t,sR t*(((n:ℝ)*ε) • Z00+Zr).ofLp t
  set P2 := ∑ t,matSlot X t*matSlot Dn t
  set AP := ∑ t,sR t*((allPairs U⁻¹ (symC _ hZ).val) t).re
  set L := fourthTensorPair (energyR2 U⁻¹ X) (toF Z00)
  set Dv := χ r/n*quadraticTensorPair X Dn
  have key : (n:ℝ)*ε*(24*G4)-χ r*((n:ℝ)*ε^2*(2*G2))=
      (n:ℝ)*ε*(24*(G4-P4))+((n:ℝ)*ε)^2*(L-Dv)+
      2*(-(((n:ℝ)*ε)*inner ℝ (descL U⁻¹ 1 Zr) (WithLp.toLp 2 (matSlot X) : Ten J 2)))-
      χ r*((n:ℝ)*ε^2)*(2*(G2-P2)) := by
    simp only [P4,sp,Dv,qp]
    rw [← e00,rd]
    field_simp
    ring
  rw [key]
  have t1 : |(n:ℝ)*ε*(24*(G4-P4))| ≤ |(n:ℝ)*ε| *(24*(3*ε*|AP|+
      Real.sqrt (∑ t,sR t^2)*(ε^2*ρ1*cLength (symC _ hZ).val))) := by
    rw [abs_mul _ (24*(G4-P4)),abs_mul 24,abs_of_pos (by norm_num : (0:ℝ)<24)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (abs_nonneg _)
    have e : G4-P4=(G4-P4+3*ε*AP)-3*ε*AP := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (3*ε),abs_of_nonneg (by positivity : (0:ℝ) ≤ 3*ε)]
    linarith
  have t2 : |((n:ℝ)*ε)^2*(L-Dv)| ≤ ((n:ℝ)*ε)^2*((6/5*((L1+sd*L0)/n*K)*(1+n*r)^((5:ℝ)/6)+
      L0*K*(1+n*min r 1)^(-((1:ℝ)/6)))/n) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left l0 (sq_nonneg _)
  have t3 : |2*(-(((n:ℝ)*ε)*inner ℝ (descL U⁻¹ 1 Zr) (WithLp.toLp 2 (matSlot X) : Ten J 2)))| ≤
      2*(β*‖(WithLp.toLp 2 (matSlot X) : Ten J 2)‖) := by
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left cs (by norm_num)
  have t4 : |χ r*((n:ℝ)*ε^2)*(2*(G2-P2))| ≤
      |χ r*((n:ℝ)*ε^2)| *(2*(Real.sqrt (∑ t,matSlot X t^2)*(ε*ρ0*cLength (symC _ hDn).val))) := by
    rw [abs_mul _ (2*(G2-P2)),abs_mul 2,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g0 (by norm_num)) (abs_nonneg _)
  have := abs_add_le ((n:ℝ)*ε*(24*(G4-P4))+((n:ℝ)*ε)^2*(L-Dv)) (2*(-(((n:ℝ)*ε)*inner ℝ (descL U⁻¹ 1 Zr)
    (WithLp.toLp 2 (matSlot X) : Ten J 2))))
  have := abs_add_le ((n:ℝ)*ε*(24*(G4-P4))) (((n:ℝ)*ε)^2*(L-Dv))
  have := abs_sub ((n:ℝ)*ε*(24*(G4-P4))+((n:ℝ)*ε)^2*(L-Dv)+2*(-(((n:ℝ)*ε)*inner ℝ (descL U⁻¹ 1 Zr)
    (WithLp.toLp 2 (matSlot X) : Ten J 2)))) (χ r*((n:ℝ)*ε^2)*(2*(G2-P2)))
  linarith

/-- The insertions `l\ge1` of the summed level zero. -/
def zRest0 (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (χ : ℝ → ℝ)
    (C : Matrix J J ℝ) (P : ℕ) (r : ℝ) : Ten J 4 :=
  ∑ l ∈ range P,recSlab (U) (U)⁻¹ ε b0 Hh sc a τ z χ (src0Tr hε hs C) 0 (l+1) r

/-- **The summed level zero**: `nε` times the window `l=0`, plus the insertions. -/
theorem zTTr0_split (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) {C : Matrix J J ℝ} (hC : ∀ a b,C a b=C b a) (P : ℕ) (r : ℝ) :
    (zTTr hε hs b0 Hh sc a τ z χ C P 0 r : Ten J 4)=((n:ℝ)*ε) • duh ((n:ℝ) • cSum (j:=4) (D)ᵀ-sc 0 • 1)
      (fun u => χ u • r2T (U)⁻¹ C) r+zRest0 hε hs b0 Hh sc a τ z χ C P r := by
  unfold zTTr slabSum zRest0
  rw [sum_range_succ']
  refine (add_comm _ _).trans ?_
  congr 1
  refine (rec0_alloc hε hs b0 Hh sc a τ z hχ (src0Tr hε hs C) 0 r).trans ?_
  rw [alloc_zero _ (hχ.smul continuous_const)]
  have e : (fun u => χ u • src0Tr hε hs C)=fun u => ((n:ℝ)*ε) • (χ u • r2T (U)⁻¹ C) := by
    funext u
    rw [src0Tr,ContinuousLinearMap.smul_apply,rise_r2 _ hC,smul_comm]
  rw [e,duh_smul]

/-- The window `l=0` of level zero is slot symmetric. -/
theorem duh0_sym (sd : ℝ) {χ : ℝ → ℝ} (hχ : Continuous χ) (C : Matrix J J ℝ) (r : ℝ) :
    SlotSymmetric (duh ((n:ℝ) • cSum (j:=4) (D)ᵀ-sd • 1) (fun u => χ u • r2T (U)⁻¹ C) r).ofLp := by
  refine sym_of_fixed fun p => ?_
  have hr2 : permL p (r2T (U)⁻¹ C)=r2T (U)⁻¹ C := by
    ext t; exact r2_sym _ C p t
  refine (duh_comm ((n:ℝ) • cSum (j:=4) (D)ᵀ-sd • 1) (permL p)
    (commute_level (permL p) (cSum (j:=4) (D)ᵀ) (permL_cSum _ p) _ _)
    (f:=fun u => χ u • r2T (U)⁻¹ C) (hχ.smul continuous_const) r).trans ?_
  simp only [map_smul,hr2]

end first

/-- A two-slot array as a matrix. -/
def matOf (a : SlotArray J 2) : Matrix J J ℝ := fun x y => a ![x,y]

omit [NeZero M] in
theorem matSlot_matOf (a : SlotArray J 2) : matSlot (matOf a)=a := by
  funext t
  simp only [matSlot,matOf]
  congr 1
  funext i; fin_cases i <;> rfl

omit [NeZero M] in
theorem matOf_symm {a : SlotArray J 2} (ha : SlotSymmetric a) (x y : J) :
    matOf a x y=matOf a y x := by
  have := ha (Equiv.swap 0 1) ![y,x]
  simp only [matOf]
  rw [← this]
  congr 1
  funext i; fin_cases i <;> simp [slotPerm]

section slab
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M one_pos zero_le_one hε hs)

set_option maxHeartbeats 8000000 in
/-- **The lowest grade on one slab**, every input of `first_grade_t` read by the test size `N`. -/
theorem first_slab (hn : 0<n) (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ χ' : ℝ → ℝ} (hχ : ∀ x,HasDerivAt χ (χ' x) x) (hχ' : Continuous χ')
    (hχc : Continuous χ) (C : Matrix J J ℝ) (hC : ∀ a b,C a b=C b a) (P : ℕ)
    {L0 L1 K B r β βR F Dd N : ℝ} (hL0 : ∀ x,|χ x| ≤ L0) (hL1 : ∀ x,|χ' x| ≤ L1) (hsd : 0 ≤ sc 0)
    (hK : 0 ≤ K) (hB : 1 ≤ B) (hr : 0 ≤ r) (hrB : r ≤ B)
    (rg : ℕ → ℝ) (Og : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] (Ph → ℂ))
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (hD : ∀ k,k ≤ 1 → DiagonalGradeEstimate (U) 1 1 ε (rg k) (Og k) (Eg k) (Qg k)) (hεr : ε*rg 0 ≤ 1/2)
    (hr0 : 0 ≤ rg 0) (hr1 : 0 ≤ rg 1)
    (h : ∀ k,SlotArray J (2*k+2)) (hh : SlotSymmetric (h 0))
    (hN : ‖(slotObservable one_pos zero_le_one hε (d:=2*0) (U) (h 0)).val‖ ≤ N)
    (tail : ∀ a b,0 ≤ a → a ≤ b → b ≤ B*n → |∫ t in a..b,dnP hε hs (matOf (h 0)) C t| ≤ K*(1+a)^(-((1:ℝ)/6)))
    (hβ : ‖((n:ℝ)*ε) • descL (U)⁻¹ 1 (zRest0 hε hs b0 Hh sc a τ z χ C P r)‖ ≤ β)
    (hF : ‖zTTr hε hs b0 Hh sc a τ z χ C P 0 r‖ ≤ F) (hβR : 0 ≤ βR)
    (read : ∀ {d : ℕ} (e : MarkLayout (2*0+4) d) (u v : Equiv.Perm I) (ic c' : Bool),
      cLength (EulerSum.read193 ![u,v] (U) 0 e ![ic,c']
        (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχc P 0 r))).val) ≤ βR)
    (hDd : ‖(WithLp.toLp 2 (matSlot (physicalFourthReturn one_pos zero_le_one hε hs C)) : Ten J 2)‖ ≤ Dd) :
    |lvL hε hs b0 Hh sc a τ z χ C hχc P r Eg h 0-
      χ r*((n:ℝ)*ε^2*(((2*0+2).factorial:ℝ)*∑ t,h 0 t*((Eg 0 (symC (matSlot (dnLin one_pos zero_le_one hε hs C))
        (matSlot_symm (physical_fourth_return_symmetric one_pos zero_le_one hε hs C)))).val t).re))| ≤
      |(n:ℝ)*ε| *(24*(3*ε*(raiseCost 1 1*(Real.sqrt 2*N)*(((3+1:ℕ):ℝ)^2*((1+1/1)^2*βR)))+
        raiseCost 1 1*(Real.sqrt 2*N)*(ε^2*rg 1*F)))+
      ((n:ℝ)*ε)^2*((6/5*((L1+sc 0*L0)/n*K)*(1+n*r)^((5:ℝ)/6)+L0*K*(1+n*min r 1)^(-((1:ℝ)/6)))/n)+
      2*(β*N)+|χ r*((n:ℝ)*ε^2)| *(2*(N*(ε*rg 0*Dd))) := by
  set X := matOf (h 0) with hXd
  have hX0 : h 0=matSlot X := (matSlot_matOf _).symm
  have hXs : ∀ a b,X a b=X b a := matOf_symm hh
  have hsplit := zTTr0_split hε hs b0 Hh sc a τ z hχc hC P r
  have h00 := duh0_sym hε hs (sc 0) hχc C r
  have hZ0 := sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχc P 0 r)
  have hZ : SlotSymmetric (((n:ℝ)*ε) • duh ((n:ℝ) • cSum (j:=4) (D)ᵀ-sc 0 • 1)
      (fun u => χ u • r2T (U)⁻¹ C) r+zRest0 hε hs b0 Hh sc a τ z χ C P r).ofLp := by
    rw [← hsplit]; exact hZ0
  have hsym : symC _ hZ0=symC _ hZ := symC_congr (congrArg WithLp.ofLp hsplit) _ _
  have hDn := matSlot_symm (physical_fourth_return_symmetric one_pos zero_le_one hε hs C)
  have fg := first_grade_t hε hs hn hχ hχ' hL0 hL1 hsd hK hB hr hrB (hD 0 (by omega)) (hD 1 (by omega)) X C hXs tail
    (zRest0 hε hs b0 Hh sc a τ z χ C P r) hβ h00 hZ hDn
  -- the left sides agree
  have eL : lvL hε hs b0 Hh sc a τ z χ C hχc P r Eg h 0-
      χ r*((n:ℝ)*ε^2*(((2*0+2).factorial:ℝ)*∑ t,h 0 t*((Eg 0 (symC (matSlot (dnLin one_pos zero_le_one hε hs C))
        (matSlot_symm (physical_fourth_return_symmetric one_pos zero_le_one hε hs C)))).val t).re))=
      (n:ℝ)*ε*(((2*(0+1)+2).factorial:ℝ)*∑ t,slotRaise (U)⁻¹ (matSlot X) t*((Eg 1 (symC _ hZ)).val t).re)-
      χ r*((n:ℝ)*ε^2*(((2*0+2).factorial:ℝ)*∑ t,matSlot X t*((Eg 0 (symC _ hDn)).val t).re)) := by
    unfold lvL
    rw [← hsym,← hX0]
    rfl
  rw [eL]
  refine fg.trans ?_
  -- the test sizes
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  have hc := test_coef_le hε (hD 0 (by omega)) hεr hh hN
  have f2 : Real.sqrt ((2*0+2).factorial:ℝ)=Real.sqrt 2 := by norm_num [Nat.factorial]
  rw [f2] at hc
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hX2 : Real.sqrt (∑ t,matSlot X t^2) ≤ N := by
    rw [← hX0]; nlinarith [Real.sqrt_nonneg (∑ t,h 0 t^2)]
  have hXn : ‖(WithLp.toLp 2 (matSlot X) : Ten J 2)‖ ≤ N := by
    rw [EuclideanSpace.norm_eq]; simpa using hX2
  have hrs := raise_sqrt_le hε hs (d:=1) (h 0)
  have f4 : Real.sqrt ((1+3).factorial:ℝ) ≥ 1 := by
    rw [ge_iff_le,Real.one_le_sqrt]; norm_num [Nat.factorial]
  have f2' : Real.sqrt ((1+1).factorial:ℝ)=Real.sqrt 2 := by norm_num [Nat.factorial]
  rw [f2'] at hrs
  have hR0 : 0 ≤ raiseCost 1 1 := Real.sqrt_nonneg _
  have hsR : Real.sqrt (∑ t,slotRaise (U)⁻¹ (matSlot X) t^2) ≤ raiseCost 1 1*(Real.sqrt 2*N) := by
    rw [← hX0]
    have := Real.sqrt_nonneg (∑ t,slotRaise (U)⁻¹ (h 0) t^2)
    calc Real.sqrt (∑ t,slotRaise (U)⁻¹ (h 0) t^2) ≤ Real.sqrt ((1+3).factorial:ℝ)*
          Real.sqrt (∑ t,slotRaise (U)⁻¹ (h 0) t^2) := le_mul_of_one_le_left this f4
      _ ≤ _ := hrs.trans (mul_le_mul_of_nonneg_left hc hR0)
  -- the two-leg reading
  have hap := allPairs_read one_pos zero_le_one hε hs (k:=3) (symC _ hZ).val hβR (fun e u v ic c' => by
    rw [← hsym]; exact read e u v ic c')
  have hAP := (EulerSum.re_pair_le (slotRaise (U)⁻¹ (matSlot X)) (allPairs (U)⁻¹ (symC _ hZ).val)).trans
    (mul_le_mul hsR hap (Real.sqrt_nonneg _) (by positivity))
  have hcl : cLength (symC _ hZ).val ≤ F := by
    rw [← hsym]; simp only [symC]; rw [cLength_cSlots]; exact hF
  have hcD : cLength (symC _ hDn).val ≤ Dd := by
    simp only [symC]; rw [show cSlots (matSlot (physicalFourthReturn one_pos zero_le_one hε hs C))=
      cSlots (WithLp.toLp 2 (matSlot (physicalFourthReturn one_pos zero_le_one hε hs C)) : Ten J 2).ofLp from rfl,
      cLength_cSlots]; exact hDd
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have hε2 : 0 ≤ ε^2*rg 1 := by positivity
  have hερ : 0 ≤ ε*rg 0 := by positivity
  have hcl0 : 0 ≤ cLength (symC _ hZ).val := Real.sqrt_nonneg _
  have hcD0 : 0 ≤ cLength (symC _ hDn).val := Real.sqrt_nonneg _
  refine add_le_add (add_le_add (add_le_add ?_ le_rfl) ?_) ?_
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hAP (by positivity))
      (mul_le_mul hsR (mul_le_mul_of_nonneg_left hcl hε2) (mul_nonneg hε2 hcl0) (by positivity)))
      (by norm_num)) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXn hβ0) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul hX2
      (mul_le_mul_of_nonneg_left hcD hερ) (mul_nonneg hερ hcD0) hN0) (by norm_num)) (abs_nonneg _)
/-- The quadratic test coefficient is read by its observable. -/
theorem h0_norm_le {rg0 : ℝ} {O : symmetricTensors J (2*0+1+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    (hD0 : DiagonalGradeEstimate (U) 1 1 ε rg0 O E Q) (hεr : ε*rg0 ≤ 1/2)
    {h0 : SlotArray J (2*0+2)} (hh : SlotSymmetric h0) {N : ℝ}
    (hN : ‖(slotObservable one_pos zero_le_one hε (d:=2*0) (U) h0).val‖ ≤ N) :
    ‖(WithLp.toLp 2 (matSlot (matOf h0)) : Ten J 2)‖ ≤ N := by
  have hc := test_coef_le hε hD0 hεr hh hN
  have f2 : Real.sqrt ((2*0+2).factorial:ℝ)=Real.sqrt 2 := by norm_num [Nat.factorial]
  rw [f2] at hc
  rw [matSlot_matOf,EuclideanSpace.norm_eq]
  have hs2 : 0 < Real.sqrt 2 := by positivity
  simp only [Real.norm_eq_abs,sq_abs]
  nlinarith [Real.sqrt_nonneg (∑ t,h0 t^2)]

/-- The quadratic tensor norm is `√2` times the slot norm. -/
theorem qn_eq (X : Matrix J J ℝ) :
    quadraticTensorNorm X=Real.sqrt 2*‖(WithLp.toLp 2 (matSlot X) : Ten J 2)‖ := by
  have e1 : ‖(WithLp.toLp 2 (matSlot X) : Ten J 2)‖=Real.sqrt (∑ t,matSlot X t^2) := by
    rw [EuclideanSpace.norm_eq]; simp
  have e2 : ∑ t,matSlot X t^2=∑ d,∑ a,X d a^2 := by
    have := matSlot_pair X X; simp only [← sq] at this; exact this
  rw [e1,e2,quadraticTensorNorm,quadraticCoeffSq,Real.sqrt_mul (by positivity)]
  norm_num [Nat.factorial]

/-- A bound of the `D_n` pairings bounds `D_nC` itself. -/
theorem dn_norm_le {Y C : Matrix J J ℝ} {Cr : ℝ} (hCr : 0 ≤ Cr)
    (hret : |quadraticTensorPair Y Y| ≤ Cr*(quadraticTensorNorm Y*quadraticTensorNorm C)) :
    ‖(WithLp.toLp 2 (matSlot Y) : Ten J 2)‖ ≤ Cr*‖(WithLp.toLp 2 (matSlot C) : Ten J 2)‖ := by
  set v := ‖(WithLp.toLp 2 (matSlot Y) : Ten J 2)‖
  set w := ‖(WithLp.toLp 2 (matSlot C) : Ten J 2)‖
  have hv : 0 ≤ v := norm_nonneg _
  have hw : 0 ≤ w := norm_nonneg _
  have e : quadraticTensorPair Y Y=2*v^2 := by
    have e1 : v=Real.sqrt (∑ t,matSlot Y t^2) := by
      simp only [v]; rw [EuclideanSpace.norm_eq]; simp
    have e2 : ∑ t,matSlot Y t^2=∑ d,∑ a,Y d a*Y d a := by
      have := matSlot_pair Y Y; simp only [← sq] at this ⊢; exact this
    rw [e1,Real.sq_sqrt (by positivity),e2]
    simp only [quadraticTensorPair]; norm_num [Nat.factorial]
  rw [e,qn_eq,qn_eq,abs_of_nonneg (by positivity)] at hret
  have h2 : Real.sqrt 2*v*(Real.sqrt 2*w)=2*(v*w) := by
    rw [show Real.sqrt 2*v*(Real.sqrt 2*w)=(Real.sqrt 2*Real.sqrt 2)*(v*w) by ring,
      Real.mul_self_sqrt (by norm_num)]
  rw [h2] at hret
  rcases hv.eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg hCr hw
  · nlinarith

/-- `x^m/m!\le xe^x` for `m\ge1`. -/
theorem pow_div_fact_le {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    x^(j+1)/((j+1).factorial:ℝ) ≤ x*Real.exp x := by
  have h1 := Real.pow_div_factorial_le_exp x hx j
  have hf : ((j.factorial:ℕ):ℝ) ≤ ((j+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ j)
  have hf0 : (0:ℝ) < (j.factorial:ℝ) := by exact_mod_cast j.factorial_pos
  calc x^(j+1)/((j+1).factorial:ℝ) ≤ x^(j+1)/(j.factorial:ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hf0 hf
    _ = x*(x^j/(j.factorial:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hx

/-- **The insertions of level zero, descended**: the sum over `l=1..P` of `src_alloc_slab`. -/
theorem zRest0_desc_le (hn : 0<n) (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) (hH : 0 ≤ Hh) (hτH : ∀ i,|τ i| ≤ Hh) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχ1 : ∀ x,|χ x| ≤ 1) (hsc : 0 ≤ sc 0) (C : Matrix J J ℝ) (hC : ∀ a b,C a b=C b a)
    (hC1 : ‖(WithLp.toLp 2 (matSlot C) : Ten J 2)‖=1) (P : ℕ) {B CL Tst' r : ℝ} (hb0 : b0=n*ε^2)
    (hCL : 0<CL) (hr : 0 ≤ r) (hrB : r ≤ B) (hTst : n*B+(P:ℝ)*(2*Hh) ≤ Tst')
    (decay : ∀ u ∈ Set.Icc (0:ℝ) Tst',positionMaximum (U) (U)⁻¹ u≤CL*(1+u)^(-((7:ℝ)/6))) :
    ‖((n:ℝ)*ε) • descL (U)⁻¹ 1 (zRest0 hε hs b0 Hh sc a τ z χ C P r)‖ ≤
      (P:ℝ)*(1+6*∑ i,|a i|)^P*(b0*48*(Real.sqrt (physRowConst 1)*(Real.sqrt (physRowConst 1^3)*
        EulerSum.mixedCost44 1 CL*((b0/n)*Real.exp (b0*B)*(13/12*(1+n*B)^((12:ℝ)/13)))))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb00 : 0 ≤ b0 := by rw [hb0]; positivity
  have hsa : 0 ≤ ∑ i,|a i| := sum_nonneg fun _ _ => abs_nonneg _
  set R := b0*48*(Real.sqrt (physRowConst 1)*(Real.sqrt (physRowConst 1^3)*
        EulerSum.mixedCost44 1 CL*((b0/n)*Real.exp (b0*B)*(13/12*(1+n*B)^((12:ℝ)/13))))) with hRd
  have hR : 0 ≤ R := by
    have := (EulerSum.mixed_cost_pos (ν:=1) hCL).le
    have hnB : 0 ≤ 1+(n:ℝ)*B := by have := mul_nonneg hn'.le (hr.trans hrB); linarith
    have := Real.rpow_nonneg hnB ((12:ℝ)/13)
    simp only [hRd]; positivity
  have hX1 : 1 ≤ 1+6*∑ i,|a i| := by linarith
  have hS0 : SlotSymmetric (WithLp.toLp 2 (matSlot C) : Ten J 2).ofLp := matSlot_symm hC
  unfold zRest0
  rw [map_sum,smul_sum]
  refine (norm_sum_le _ _).trans ?_
  have hsum : ∑ l ∈ range P,(1+6*∑ i,|a i|)^P*R=(P:ℝ)*(1+6*∑ i,|a i|)^P*R := by
    rw [sum_const,card_range,nsmul_eq_mul]; ring
  rw [← hsum]
  refine sum_le_sum fun l hl => ?_
  have hlP : l+1 ≤ P := mem_range.1 hl
  have hw : ∀ t ∈ Set.Icc 0 (n*r),|(b0*(t/n))^(l+1)/((l+1).factorial:ℝ)*Real.exp (-(sc 0*(t/n)))*χ (r-t/n)| ≤
      0+(b0/n)*Real.exp (b0*B)*t := by
    intro t ht
    have ht0 := ht.1
    have htn : t/n ≤ B := by rw [div_le_iff₀ hn']; nlinarith [ht.2]
    have hy0 : 0 ≤ b0*(t/n) := by positivity
    have h1 := pow_div_fact_le hy0 l
    have h2 : Real.exp (b0*(t/n)) ≤ Real.exp (b0*B) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htn hb00)
    have h3 : Real.exp (-(sc 0*(t/n))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ sc 0*(t/n) := by positivity
      linarith)
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b0*(t/n))^(l+1)/((l+1).factorial:ℝ)),
      abs_of_pos (Real.exp_pos _),zero_add]
    calc (b0*(t/n))^(l+1)/((l+1).factorial:ℝ)*Real.exp (-(sc 0*(t/n)))*|χ (r-t/n)|
        ≤ (b0*(t/n)*Real.exp (b0*(t/n)))*1*1 := by
          gcongr
          · exact hχ1 _
      _ ≤ (b0*(t/n))*Real.exp (b0*B) := by rw [mul_one,mul_one]; exact mul_le_mul_of_nonneg_left h2 hy0
      _ = _ := by ring
  have hTst' : n*r+(0+((l+1:ℕ):ℝ)*(Hh+Hh)) ≤ Tst' := by
    have : ((l+1:ℕ):ℝ) ≤ P := by exact_mod_cast hlP
    have : (n:ℝ)*r ≤ n*B := mul_le_mul_of_nonneg_left hrB hn'.le
    nlinarith
  have sa := src_alloc_slab one_pos hε hs hn (Sum.inl (0,0)) hH hH a τ (fun i => by
      have := neg_abs_le (τ i); linarith [hτH i]) (fun i => (le_abs_self _).trans (hτH i)) z (l+1) hb0 hCL hr
    le_rfl (by positivity) hTst' decay χ hχ (WithLp.toLp 2 (matSlot C)) hS0 hw (s:=sc 0)
  have er : recSlab (U) (U)⁻¹ ε b0 Hh sc a τ z χ (src0Tr hε hs C) 0 (l+1) r=
      alloc ((n:ℝ) • cSum (j:=1+3) (D)ᵀ-sc 0 • 1) (grP (U) Hh a τ z (1+3)) b0 (l+1)
        (fun u => χ u • (((n:ℝ)*ε) • riseL (U)⁻¹ 1) (WithLp.toLp 2 (matSlot C))) r :=
    rec0_alloc hε hs b0 Hh sc a τ z hχ (src0Tr hε hs C) (l+1) r
  rw [er]
  refine sa.trans ?_
  rw [hC1,mul_one,mul_zero,zero_add]
  have hp := physRowConst_nonneg (1:ℝ)
  have hmc := (EulerSum.mixed_cost_pos (ν:=1) hCL).le
  have hpow : (((1+3:ℕ):ℝ)*∑ i,|a i|)^(l+1) ≤ (1+6*∑ i,|a i|)^P :=
    (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _).trans (pow_le_pow_right₀ hX1 hlP)
  have hr13 : (1+n*r)^((12:ℝ)/13) ≤ (1+n*B)^((12:ℝ)/13) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
  rw [abs_of_nonneg hb00]
  have f : ((((1+3).factorial:ℝ)/((1+1).factorial:ℝ))*(((1:ℕ):ℝ)+1)^2)=48 := by norm_num [Nat.factorial]
  rw [f]
  simp only [hRd]
  have hk1 : 0 ≤ (b0/n)*Real.exp (b0*B) := by positivity
  calc _ ≤ b0*(48*(√(physRowConst 1)*((1+6*∑ i,|a i|)^P*((√(physRowConst 1^3)*
        EulerSum.mixedCost44 1 CL)*((b0/n)*Real.exp (b0*B)*(13/12*(1+n*B)^((12:ℝ)/13))))))) := by
        gcongr
    _ = _ := by ring

end slab

/-- The time profile of the `D_n` window error integrates to a negligible size. -/
theorem profile_int_le {n : ℕ} (hn : 1 ≤ (n:ℝ)) {B : ℝ} (hB : 1 ≤ B) :
    ∫ r in (0)..B,(1+n*min r 1)^(-((1:ℝ)/6)) ≤ (n:ℝ)^(-(1/2:ℝ))+B*(n:ℝ)^(-(1/12:ℝ)) := by
  have hn0 : (0:ℝ) < n := by linarith
  set δ := (n:ℝ)^(-(1/2:ℝ)) with hδd
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hδB : δ ≤ B := hδ1.trans hB
  set f := fun r : ℝ => (1+n*min r 1)^(-((1:ℝ)/6)) with hfd
  have hcont : ContinuousOn f (Set.Icc 0 B) :=
    ((continuous_const.add (continuous_const.mul (continuous_id.min continuous_const))).continuousOn).rpow_const
      fun x hx => Or.inl (by
        have h0 : (0:ℝ) ≤ min x 1 := le_min hx.1 zero_le_one
        have := mul_nonneg (by linarith : (0:ℝ) ≤ n) h0
        exact (by linarith : (0:ℝ) < 1+n*min x 1).ne')
  have i1 : IntervalIntegrable f MeasureTheory.volume 0 δ :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl hδB)).intervalIntegrable_of_Icc hδ0
  have i2 : IntervalIntegrable f MeasureTheory.volume δ B :=
    (hcont.mono (Set.Icc_subset_Icc hδ0 le_rfl)).intervalIntegrable_of_Icc hδB
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have b1 : ∫ r in (0)..δ,f r ≤ ∫ r in (0)..δ,(1:ℝ) := by
    refine intervalIntegral.integral_mono_on hδ0 i1 intervalIntegrable_const fun x hx => ?_
    have : 0 ≤ min x 1 := le_min hx.1 zero_le_one
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by norm_num)
  have hnd : (n:ℝ)*δ=(n:ℝ)^(1/2:ℝ) := by
    rw [hδd]
    calc (n:ℝ)*(n:ℝ)^(-(1/2:ℝ))=(n:ℝ)^(1:ℝ)*(n:ℝ)^(-(1/2:ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn0]; norm_num
  have b2 : ∫ r in δ..B,f r ≤ ∫ r in δ..B,(n:ℝ)^(-(1/12:ℝ)) := by
    refine intervalIntegral.integral_mono_on hδB i2 intervalIntegrable_const fun x hx => ?_
    have hm : δ ≤ min x 1 := le_min hx.1 hδ1
    have hpos : 0 < (n:ℝ)^(1/2:ℝ) := by positivity
    have hle : (n:ℝ)^(1/2:ℝ) ≤ 1+n*min x 1 := by
      rw [← hnd]; nlinarith
    calc f x ≤ ((n:ℝ)^(1/2:ℝ))^(-((1:ℝ)/6)) := Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hn0.le]; norm_num
  have c1 : ∫ r in (0)..δ,(1:ℝ)=δ := by simp
  have c2 : ∫ r in δ..B,(n:ℝ)^(-(1/12:ℝ))=(B-δ)*(n:ℝ)^(-(1/12:ℝ)) := by simp
  rw [c1] at b1; rw [c2] at b2
  have : 0 ≤ (n:ℝ)^(-(1/12:ℝ)) := by positivity
  nlinarith

theorem scTest_zero (n : ℕ) : scTest n 0=0 := by
  unfold scTest; rw [if_pos (Nat.zero_le _)]

theorem rpow_div_le' {n : ℕ} (hn : 1 ≤ (n:ℝ)) {x p : ℝ} (hx : 0 ≤ x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1+n*x)^p/n ≤ (1+x)*(n:ℝ)^(p-1) := by
  have hn0 : (0:ℝ) < n := by linarith
  have h1 : 1+n*x ≤ n*(1+x) := by nlinarith
  have h2 : (1+n*x)^p ≤ (n:ℝ)^p*(1+x) := by
    calc (1+n*x)^p ≤ ((n:ℝ)*(1+x))^p := Real.rpow_le_rpow (by positivity) h1 hp0
      _ = (n:ℝ)^p*(1+x)^p := Real.mul_rpow hn0.le (by positivity)
      _ ≤ (n:ℝ)^p*(1+x) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (1+x)^p ≤ (1+x)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hp1
            _ = 1+x := Real.rpow_one _
  calc (1+n*x)^p/n ≤ ((n:ℝ)^p*(1+x))/n := div_le_div_of_nonneg_right h2 hn0.le
    _ = (1+x)*((n:ℝ)^p/n) := by ring
    _ = _ := by rw [Real.rpow_sub_one hn0.ne' p]

open Filter Topology Set in
set_option maxHeartbeats 32000000 in
/-- **The lowest test grade along the sequence** (read-back item 1). Uniformly in the normalized
symmetric source `C`, `r\in[0,B_*]` and the test `h` (`O_2h_0=GR_1x`),
`|L_0-χ(r)b_0\,2!⟨h_0,E_2D_nC⟩|\le(e_k+e'_k(1+n\min(r,1))^{-1/6})‖x‖_-` with `e` negligible and
`e'` coarse; the profile integrates over `[0,B_*]` to a negligible size (`profile_int_le`). -/
theorem first_seq (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ}
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps 1 C0 (nS k) (a k) (τ k) (z k)) {c : ℝ}
    {Cd : ℝ} (hCd : 0 ≤ Cd) :
    ∃ e e2 : ℕ → ℝ,Negl nS e ∧ (∀ k,0 ≤ e2 k) ∧
      Negl nS (fun k => e2 k*((nS k:ℝ)^(-(1/2:ℝ))+testB (nS k)*(nS k:ℝ)^(-(1/12:ℝ)))) ∧ ∀ᶠ k in atTop,
      ∀ C : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,
      ∀ (hχ : Continuous (testChi (testB (nS k)))),
      (∀ a b,C a b=C b a) → ‖(WithLp.toLp 2 (matSlot C) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 →
      ∀ r ∈ Icc 0 (testB (nS k)),
      ∀ (rg : ℕ → ℝ) (Og : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ]
          (Phase (nS k) (MS k) → ℂ))
        (Eg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) ≃ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1))
        (Qg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1)),
      (∀ j,j ≤ mTest (nS k)+3 → DiagonalGradeEstimate (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 1 (εS k)
        (rg j) (Og j) (Eg j) (Qg j)) →
      (∀ j,0 ≤ rg j) → (∀ j,rg j ≤ Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4)) → εS k*rg 0 ≤ 1/2 →
      ∀ (x : gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1)))
        (h : ∀ j,SlotArray (SlabCoord (Site (nS k) (MS k))) (2*j+2)) (_ : SlotSymmetric (h 0))
        (_ : (slotObservable one_pos zero_le_one (hε0 k) (d:=2*0)
            (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (h 0)).val=
          ((grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨1,by
              have := mStar_ge (nS k); omega⟩ x :
              gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1))) :
                MeasureTheory.Lp ℝ 2 (gibbs (nS k) (MS k) 1 1 (εS k)))),
      |lvL (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
          (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg h 0-
        testChi (testB (nS k)) r*((nS k:ℝ)*εS k^2*(((2*0+2).factorial:ℝ)*∑ t,h 0 t*((Eg 0
          (symC (matSlot (dnLin one_pos zero_le_one (hε0 k) (hs k) C))
          (matSlot_symm (physical_fourth_return_symmetric one_pos zero_le_one (hε0 k) (hs k) C)))).val t).re))| ≤
        (e k+e2 k*(1+(nS k:ℝ)*min r 1)^(-((1:ℝ)/6)))*
          ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖ := by
  classical
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := (by positivity : (0:ℝ) ≤ (nS 0:ℝ)*εS 0^2).trans (hnε1 0)
  have hM' : ∀ k,(nS k:ℝ) ≤ (1/aM)*MS k := fun k => by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ haM,mul_comm]; exact hM k
  obtain ⟨E0,cq,hE0,-,hcq,hdec⟩ := slab_position_decay_q one_pos (A:=1/aM) (by positivity)
  obtain ⟨E1,Cr,hE1,-,hCr,hret⟩ := slab_return_bound one_pos (A:=1/aM) (by positivity)
  obtain ⟨Dχ,hDχ0,hDχ⟩ := chi0_deriv_bound
  obtain ⟨FS,hFc,hF0,hFev⟩ := slabSum_coarse_seq one_pos nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat
  obtain ⟨βS,hβN,hβ0,hβev⟩ := zread_seq one_pos nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat
  set Hk : ℕ → ℝ := fun k => Tst (nS k)^C0 with hHkd
  have hTst1 : ∀ k,1 ≤ Tst (nS k) := fun k => Real.one_le_exp (by
    have := cutU_nonneg (nS k); positivity)
  have hH0 : ∀ k,0 ≤ Hk k := fun k => Real.rpow_nonneg (by linarith [hTst1 k]) _
  obtain ⟨-,-,hCL1,hCLc,-,hBc,-⟩ := test_scale_facts hn (ν:=1) hℓ10 εS hε0 hnε1 (Cg:=0) hcq hDχ0 Hk hH0 hco
  set CL : ℕ → ℝ := fun k => testCL cq (Hk k) (nS k) with hCLd
  set Bk : ℕ → ℝ := fun k => testB (nS k) with hBkd
  set ρm : ℕ → ℝ := fun k => Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4) with hρmd
  set sa : ℕ → ℝ := fun k => ∑ i,|a k i| with hsad
  set mc : ℕ → ℝ := fun k => EulerSum.mixedCost44 1 (CL k) with hmcd
  set pr : ℝ := physRowConst 1 with hprd
  set eC : ℝ := Real.exp (c*((1:ℕ):ℝ)) with heCd
  set cR : ℝ := raiseCost 1 1 with hcRd
  have hCLp : ∀ k,0 < CL k := fun k => lt_of_lt_of_le one_pos (hCL1 k)
  have hpr : 0 ≤ pr := physRowConst_nonneg 1
  have hcR : 0 ≤ cR := Real.sqrt_nonneg _
  have heC : 0 ≤ eC := (Real.exp_pos _).le
  have hmc0 : ∀ k,0 ≤ mc k := fun k => (EulerSum.mixed_cost_pos (ν:=1) (hCLp k)).le
  have hB1 : ∀ k,1 ≤ Bk k := fun k => one_le_testB _
  set βD : ℕ → ℝ := fun k => (Pstar (nS k):ℝ)*(1+6*sa k)^(Pstar (nS k))*(ℓ1*48*(Real.sqrt pr*
    (Real.sqrt (pr^3)*mc k*((ℓ1/nS k)*Real.exp (ℓ1*Bk k)*(13/12*(1+nS k*Bk k)^((12:ℝ)/13)))))) with hβDd
  set A1 : ℕ → ℝ := fun k => 24*(3*ℓ1*(cR*(Real.sqrt 2*eC)*(16*(4*βS k)))+
    cR*(Real.sqrt 2*eC)*(ℓ1*εS k*ρm k*FS k)) with hA1d
  set A2 : ℕ → ℝ := fun k => ℓ1*(6/5*(Dχ/Bk k)*(576*eC*CL k)*((1+Bk k)*(nS k:ℝ)^(-(1/6:ℝ)))) with hA2d
  set A3 : ℕ → ℝ := fun k => 2*eC*βD k with hA3d
  set A4 : ℕ → ℝ := fun k => ℓ1*(2*(eC*(εS k*ρm k*Cr))) with hA4d
  set e2 : ℕ → ℝ := fun k => ℓ1*(576*eC*CL k) with he2d
  -- coarse and negligible pieces
  have hmT : ∀ k,(mTest (nS k):ℝ)+4 ≤ mStar (nS k) := fun k => by exact_mod_cast mTest_le (nS k)
  have cρ : Coarse nS ρm := (coarse_mStar_exp nS hn hCd).mono (Eventually.of_forall fun k => by
    rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 4) hCd)
    have := hmT k; push_cast; linarith)
  have nε : Negl nS εS := negl_eps hn hℓ10 hnε1
  have cmc : Coarse nS mc := coarse_mixed hn 1 hCLp hCLc
  have cB1 : Coarse nS (fun k => 1+Bk k) := (Coarse.const hn 1).add hn hBc
  have hsa : ∀ᶠ k in atTop,sa k ≤ Real.exp (C0*((cutDegree (nS k):ℝ)*cutU (nS k))) :=
    hdat.mono fun k hk => hk.2.2.1.trans (le_of_eq (by unfold Tst; rw [← Real.exp_mul,mul_comm]))
  have cP : Coarse nS (fun k => (Pstar (nS k):ℝ)*(1+6*sa k)^(Pstar (nS k))) :=
    (coarse_insW hn (fun _ => 0) (fun k => Pstar (nS k)) hC0 le_rfl (SaS:=sa)
      (fun k => sum_nonneg fun _ _ => abs_nonneg _) hsa (Eventually.of_forall fun k => by simp)
      (Eventually.of_forall fun k => le_rfl)).mono (Eventually.of_forall fun k => le_of_eq (by norm_num))
  have cexp : Coarse nS (fun k => Real.exp (ℓ1*Bk k)) := coarse_of_le_exp hn (C:=9*ℓ1) (by positivity)
    (Eventually.of_forall fun k => by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ?_
      have hk0 := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k))
      have hku := ku_le (nS k)
      have hu := half_le_cutU (nS k)
      have hB : Bk k ≤ 1+(cutDegree (nS k):ℝ) := max_le (by linarith) (by linarith)
      have h1 : (cutDegree (nS k):ℝ) ≤ 2*((cutDegree (nS k):ℝ)*cutU (nS k)) := by nlinarith
      have h2 : 0 ≤ (cutDegree (nS k):ℝ)^11*cutU (nS k)^3 := by have := cutU_nonneg (nS k); positivity
      nlinarith)
  have nA1 : Negl nS A1 := by
    have p1 := hβN.mul_coarse hn (Coarse.const hn (24*3*ℓ1*cR*Real.sqrt 2*eC*64))
    have p2 := nε.mul_coarse hn (((cρ.mul hn hFc)).mul hn (Coarse.const hn (24*cR*Real.sqrt 2*eC*ℓ1)))
    exact (p1.add hn p2).mono (Eventually.of_forall fun k => le_of_eq (congrArg abs (by simp only [hA1d]; ring)))
  have nA2 : Negl nS A2 := by
    have cD : Coarse nS (fun k => Dχ/Bk k) := (Coarse.const hn Dχ).mono (Eventually.of_forall fun k => by
      rw [abs_of_nonneg (div_nonneg hDχ0 (by linarith [hB1 k])),abs_of_nonneg hDχ0]
      exact div_le_self hDχ0 (hB1 k))
    have p := (negl_rpow (nS:=nS) (1/6) (by norm_num)).mul_coarse hn
      (((cD.mul hn hCLc).mul hn cB1).mul hn (Coarse.const hn (ℓ1*6/5*576*eC)))
    exact p.mono (Eventually.of_forall fun k => le_of_eq (congrArg abs (by simp only [hA2d]; ring)))
  have nA3 : Negl nS A3 := by
    have p := (negl_rpow (nS:=nS) (1/13) (by norm_num)).mul_coarse hn
      ((((cP.mul hn cmc).mul hn cexp).mul hn cB1).mul hn
        (Coarse.const hn (2*eC*(ℓ1*48*(Real.sqrt pr*(Real.sqrt (pr^3)*(ℓ1*(13/12))))))))
    refine p.mono ?_
    filter_upwards [npos_eventually hn] with k hk
    have hn0 : (0:ℝ) < nS k := by linarith
    have hr := rpow_div_le' hk (x:=Bk k) (by linarith [hB1 k]) (p:=(12:ℝ)/13) (by norm_num) (by norm_num)
    rw [show (12:ℝ)/13-1=-(1/13:ℝ) by norm_num] at hr
    have hG : 0 ≤ 2*eC*((Pstar (nS k):ℝ)*(1+6*sa k)^(Pstar (nS k)))*(ℓ1*48*(Real.sqrt pr*(Real.sqrt (pr^3)*
        mc k*(ℓ1*Real.exp (ℓ1*Bk k)*(13/12))))) := by
      have : 0 ≤ sa k := sum_nonneg fun _ _ => abs_nonneg _
      have := hmc0 k
      positivity
    have e1 : A3 k=2*eC*((Pstar (nS k):ℝ)*(1+6*sa k)^(Pstar (nS k)))*(ℓ1*48*(Real.sqrt pr*(Real.sqrt (pr^3)*
        mc k*(ℓ1*Real.exp (ℓ1*Bk k)*(13/12)))))*((1+nS k*Bk k)^((12:ℝ)/13)/nS k) := by
      simp only [hA3d,hβDd]; field_simp
    have hnB0 : 0 ≤ 1+(nS k:ℝ)*Bk k := by
      have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (nS k)) (by linarith [hB1 k] : (0:ℝ) ≤ Bk k); linarith
    have hA3 : 0 ≤ A3 k := by
      rw [e1]; exact mul_nonneg hG (div_nonneg (Real.rpow_nonneg hnB0 _) (Nat.cast_nonneg _))
    rw [abs_of_nonneg hA3,e1]
    refine (mul_le_mul_of_nonneg_left hr hG).trans (le_trans (le_of_eq (by ring)) (le_abs_self _))
  have nA4 : Negl nS A4 :=
    (nε.mul_coarse hn (cρ.mul hn (Coarse.const hn (ℓ1*2*eC*Cr)))).mono
      (Eventually.of_forall fun k => le_of_eq (congrArg abs (by simp only [hA4d]; ring)))
  refine ⟨fun k => A1 k+A2 k+A3 k+A4 k,e2,((nA1.add hn nA2).add hn nA3).add hn nA4,
    fun k => by simp only [he2d]; have := hCLp k; positivity,?_,?_⟩
  · -- the profile
    have p := (negl_rpow (nS:=nS) (1/12) (by norm_num)).mul_coarse hn
      ((hCLc.mul hn cB1).mul hn (Coarse.const hn (ℓ1*576*eC)))
    refine p.mono ?_
    filter_upwards [npos_eventually hn] with k hk
    have hle : (nS k:ℝ)^(-(1/2:ℝ)) ≤ (nS k:ℝ)^(-(1/12:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
    have h12 : 0 ≤ (nS k:ℝ)^(-(1/12:ℝ)) := by positivity
    have h2 : 0 ≤ (nS k:ℝ)^(-(1/2:ℝ)) := by positivity
    have he2 : 0 ≤ e2 k := by simp only [he2d]; have := hCLp k; positivity
    have hb := hB1 k
    have hin : (nS k:ℝ)^(-(1/2:ℝ))+testB (nS k)*(nS k:ℝ)^(-(1/12:ℝ)) ≤ (1+Bk k)*(nS k:ℝ)^(-(1/12:ℝ)) := by
      simp only [hBkd]; nlinarith
    rw [abs_of_nonneg (mul_nonneg he2 (by positivity))]
    refine (mul_le_mul_of_nonneg_left hin he2).trans (le_trans (le_of_eq ?_) (le_abs_self _))
    simp only [he2d]; ring
  -- the pointwise bound
  have e1 : ∀ᶠ k in atTop,1 ≤ nS k := hn.eventually (eventually_ge_atTop 1)
  have e4 : ∀ᶠ k in atTop,εS k ≤ E0 := hε.eventually (Iic_mem_nhds hE0)
  have e5 : ∀ᶠ k in atTop,εS k ≤ E1 := hε.eventually (Iic_mem_nhds hE1)
  filter_upwards [e1,e4,e5,hdat,hFev,hβev] with k h1 h4 h5 hd hFk hβk
  intro C hχ hC hC1 r hr rg Og Eg Qg hD hrg0 hrgm hεr x h hh eh
  have hn0 : 0 < nS k := h1
  have hnr : (1:ℝ) ≤ nS k := by exact_mod_cast h1
  have hnr0 : (0:ℝ) < nS k := by linarith
  obtain ⟨h2T,happ,hsa',hτ',hρ1,hρ2⟩ := hd
  set W := ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖ with hWd
  have hW : 0 ≤ W := norm_nonneg _
  have hCs : SlotSymmetric (matSlot C) := matSlot_symm hC
  -- the test size
  have hN : ‖(slotObservable one_pos zero_le_one (hε0 k) (d:=2*0)
      (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (h 0)).val‖ ≤ eC*W := by
    have := grV_le_lamI one_pos zero_le_one (hε0 k) (mStar (nS k)) c ⟨1,by have := mStar_ge (nS k); omega⟩ x
    have e : ‖(slotObservable one_pos zero_le_one (hε0 k) (d:=2*0)
        (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (h 0)).val‖=
        ‖(grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨1,by
          have := mStar_ge (nS k); omega⟩ x :
          gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1)))‖ := by
      rw [show (slotObservable one_pos zero_le_one (hε0 k) (d:=2*0)
        (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (h 0)).val=_ from eh]; rfl
    rw [e]; exact this
  have hXn := h0_norm_le (hε0 k) (hs k) (hD 0 (by omega)) hεr hh hN
  -- the decay window
  set TL : ℝ := ((mTest (nS k):ℝ)+2*Pstar (nS k)+3)*(nS k*Bk k+2*Hk k) with hTLd
  have hTL0 : 0 ≤ TL := by have := hH0 k; have := hB1 k; positivity
  have decayL : ∀ u ∈ Icc (0:ℝ) TL,positionMaximum (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
      (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ u ≤ CL k*(1+u)^(-((7:ℝ)/6)) := by
    intro u hu
    exact hdec (TL/nS k) (by positivity) (nS k) (MS k) (hM' k) (εS k) (hε0 k) h4 (hs k) u hu.1
      (by rw [div_mul_cancel₀ _ hnr0.ne']; exact hu.2)
  have hrB : r ≤ Bk k := hr.2
  have hnB : (nS k:ℝ)*Bk k ≤ TL := by
    have : (0:ℝ) ≤ ((mTest (nS k):ℝ)+2*Pstar (nS k)+2)*(nS k*Bk k+2*Hk k) := by
      have := hH0 k; have := hB1 k; positivity
    have e : TL=((mTest (nS k):ℝ)+2*Pstar (nS k)+2)*(nS k*Bk k+2*Hk k)+(nS k*Bk k+2*Hk k) := by
      simp only [hTLd]; ring
    linarith [hH0 k]
  -- the tail of `D_n`
  have hX := matOf_symm hh
  have tail : ∀ a' b',0 ≤ a' → a' ≤ b' → b' ≤ Bk k*nS k →
      |∫ t in a'..b',dnP (hε0 k) (hs k) (matOf (h 0)) C t| ≤ (288*(2*(eC*W))*CL k)*(1+a')^(-((1:ℝ)/6)) := by
    intro a' b' ha hab hb
    have tl := physical_fourth_tail_of_position_decay one_pos zero_le_one (hε0 k) (hs k) (matOf (h 0)) C ha hab
      (hCLp k).le (fun t ht => decayL t ⟨ha.trans ht.1,ht.2.trans (hb.trans (by nlinarith))⟩)
    simp only [dnP]
    refine tl.trans ?_
    rw [qn_eq,qn_eq,hC1,mul_one]
    have h2 : Real.sqrt 2*‖(WithLp.toLp 2 (matSlot (matOf (h 0))) :
        Ten (SlabCoord (Site (nS k) (MS k))) 2)‖*Real.sqrt 2 ≤ 2*(eC*W) := by
      rw [show Real.sqrt 2*‖(WithLp.toLp 2 (matSlot (matOf (h 0))) :
        Ten (SlabCoord (Site (nS k) (MS k))) 2)‖*Real.sqrt 2=(Real.sqrt 2*Real.sqrt 2)*‖(WithLp.toLp 2
          (matSlot (matOf (h 0))) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖ by ring,
        Real.mul_self_sqrt (by norm_num)]
      linarith
    have := hCLp k
    have : 0 ≤ (1+a')^(-((1:ℝ)/6)) := by positivity
    norm_num
    gcongr
  -- the insertions
  have hβ := (zRest0_desc_le (hε0 k) (hs k) hn0 ((nS k:ℝ)*εS k^2) (Hk k) (scTest (nS k)) (a k) (τ k) (z k)
    (hH0 k) (fun i => hτ' i) hχ (fun x => testChi_abs_le _ _) (scTest_nonneg _ _) C hC hC1 (Pstar (nS k))
    (B:=Bk k) rfl (hCLp k) hr.1 hrB (by
      have := hH0 k; have := hB1 k
      have h1 : (0:ℝ) ≤ ((mTest (nS k):ℝ)+Pstar (nS k)+2)*(nS k*Bk k+2*Hk k) := by positivity
      have h2 : (0:ℝ) ≤ (Pstar (nS k):ℝ)*(nS k*Bk k) := by positivity
      have e : TL=((mTest (nS k):ℝ)+Pstar (nS k)+2)*(nS k*Bk k+2*Hk k)+(nS k*Bk k+2*Hk k)+
          (Pstar (nS k):ℝ)*(nS k*Bk k)+(Pstar (nS k):ℝ)*(2*Hk k) := by simp only [hTLd]; ring
      linarith) decayL).trans (show _ ≤ βD k by
        have hb0 : 0 ≤ (nS k:ℝ)*εS k^2 := by positivity
        have hsa0 : 0 ≤ sa k := sum_nonneg fun _ _ => abs_nonneg _
        have hBk0 : 0 ≤ Bk k := by linarith [hB1 k]
        set G := (Pstar (nS k):ℝ)*(1+6*sa k)^(Pstar (nS k))*(48*(Real.sqrt pr*(Real.sqrt (pr^3)*mc k*
          (13/12*(1+nS k*Bk k)^((12:ℝ)/13)))))/nS k with hGd
        have hnB0 : 0 ≤ 1+(nS k:ℝ)*Bk k := by
          have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (nS k)) hBk0; linarith
        have hG : 0 ≤ G := by
          have := hmc0 k
          exact div_nonneg (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (mul_nonneg
            (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) this)
              (mul_nonneg (by norm_num) (Real.rpow_nonneg hnB0 _)))))) (Nat.cast_nonneg _)
        have hmono : (nS k:ℝ)*εS k^2*((nS k:ℝ)*εS k^2)*Real.exp ((nS k:ℝ)*εS k^2*Bk k) ≤
            ℓ1*ℓ1*Real.exp (ℓ1*Bk k) :=
          mul_le_mul (mul_le_mul (hnε1 k) (hnε1 k) hb0 hℓ10)
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hnε1 k) hBk0)) (Real.exp_pos _).le
            (mul_nonneg hℓ10 hℓ10)
        have e1 : ((Pstar (nS k):ℝ)*(1+6*∑ i,|a k i|)^(Pstar (nS k))*((nS k:ℝ)*εS k^2*48*
            (Real.sqrt (physRowConst 1)*(Real.sqrt (physRowConst 1^3)*EulerSum.mixedCost44 1 (CL k)*
            (((nS k:ℝ)*εS k^2/nS k)*Real.exp ((nS k:ℝ)*εS k^2*Bk k)*(13/12*(1+nS k*Bk k)^((12:ℝ)/13)))))))=
            G*((nS k:ℝ)*εS k^2*((nS k:ℝ)*εS k^2)*Real.exp ((nS k:ℝ)*εS k^2*Bk k)) := by
          simp only [hGd,hsad,hmcd,hprd]; field_simp
        have e2 : βD k=G*(ℓ1*ℓ1*Real.exp (ℓ1*Bk k)) := by
          simp only [hβDd,hGd,hsad,hmcd,hprd]; field_simp
        rw [e1,e2]
        exact mul_le_mul_of_nonneg_left hmono hG)
  -- the size of the level
  have hF : ‖zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
      (testChi (testB (nS k))) C (Pstar (nS k)) 0 r‖ ≤ FS k := by
    have := hFk (WithLp.toLp 2 (matSlot C)) hCs hC1 0 (Nat.zero_le _) r hr
    have h0 : 0 ≤ Real.sqrt (nS k)*‖cSum (j:=2*0+4) (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one
      (hε0 k) (hs k)))ᵀ (zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
      (testChi (testB (nS k))) C (Pstar (nS k)) 0 r)‖ := by positivity
    exact le_trans (le_add_of_nonneg_right h0) this
  -- `D_nC`
  have hDd := dn_norm_le hCr.le
    (hret (nS k) (MS k) (hM' k) (εS k) (hε0 k) h5 (hs k) _ C
      (physical_fourth_return_symmetric one_pos zero_le_one (hε0 k) (hs k) C))
  rw [hC1,mul_one] at hDd
  have hZ := zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
    (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) 0 r
  have fs := first_slab (hε0 k) (hs k) hn0 ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
    (testChi_hasDerivAt (testB (nS k))) (testChi'_cont (testB (nS k))) hχ C hC (Pstar (nS k))
    (L0:=1) (L1:=Dχ/Bk k) (fun x => testChi_abs_le _ x) (fun x => testChi'_abs_le (by linarith [hB1 k]) hDχ x)
    (scTest_nonneg _ _) (by have := hCLp k; positivity) (hB1 k) hr.1 hrB rg Og Eg Qg (fun j hj => hD j (by omega)) hεr (hrg0 0) (hrg0 1) h hh hN
    tail hβ hF (hβ0 k) (fun e u v ic c' => hβk (WithLp.toLp 2 (matSlot C)) hCs hC1 0 (Nat.zero_le _) r hr hZ e u v ic c')
    hDd
  refine fs.trans ?_
  -- collect
  rw [scTest_zero]
  have hε := hε0 k
  have hnε := hnε1 k
  have hb0 : 0 ≤ (nS k:ℝ)*εS k^2 := by positivity
  have hnεa : |(nS k:ℝ)*εS k| = (nS k:ℝ)*εS k := abs_of_nonneg (by positivity)
  have hρ0 := hrgm 0
  have hρ1 := hrgm 1
  have hβS := hβ0 k
  have hFS := hF0 k
  have hCLk := (hCLp k).le
  have hβDk : 0 ≤ βD k := (norm_nonneg _).trans hβ
  set prof := (1+(nS k:ℝ)*min r 1)^(-((1:ℝ)/6)) with hprofd
  have hprof : 0 ≤ prof := Real.rpow_nonneg (by
    have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (nS k)) (le_min hr.1 zero_le_one); linarith) _
  have hχr : |testChi (testB (nS k)) r| ≤ 1 := testChi_abs_le _ _
  have hρ0' : 0 ≤ rg 0 := hrg0 0
  have hρ1' : 0 ≤ rg 1 := hrg0 1
  -- term 1
  have t1 : |(nS k:ℝ)*εS k| *(24*(3*εS k*(cR*(Real.sqrt 2*(eC*W))*(((3+1:ℕ):ℝ)^2*((1+1/1)^2*βS k)))+
      cR*(Real.sqrt 2*(eC*W))*(εS k^2*rg 1*FS k))) ≤ A1 k*W := by
    rw [hnεa]
    calc (nS k:ℝ)*εS k*(24*(3*εS k*(cR*(Real.sqrt 2*(eC*W))*(((3+1:ℕ):ℝ)^2*((1+1/1)^2*βS k)))+
          cR*(Real.sqrt 2*(eC*W))*(εS k^2*rg 1*FS k)))
        = 24*(3*((nS k:ℝ)*εS k^2)*(cR*(Real.sqrt 2*eC)*(16*(4*βS k)))+
          cR*(Real.sqrt 2*eC)*(((nS k:ℝ)*εS k^2)*εS k*rg 1*FS k))*W := by norm_num; ring
      _ ≤ 24*(3*ℓ1*(cR*(Real.sqrt 2*eC)*(16*(4*βS k)))+
          cR*(Real.sqrt 2*eC)*(ℓ1*εS k*ρm k*FS k))*W := by gcongr
      _ = A1 k*W := by simp only [hA1d]
  -- term 2
  have hr56 := rpow_div_le' hnr (x:=r) hr.1 (p:=(5:ℝ)/6) (by norm_num) (by norm_num)
  rw [show (5:ℝ)/6-1=-(1/6:ℝ) by norm_num] at hr56
  have hr56' : (1+(nS k:ℝ)*r)^((5:ℝ)/6)/nS k ≤ (1+Bk k)*(nS k:ℝ)^(-(1/6:ℝ)) :=
    hr56.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have t2 : ((nS k:ℝ)*εS k)^2*((6/5*((Dχ/Bk k+0*1)/nS k*(288*(2*(eC*W))*CL k))*(1+nS k*r)^((5:ℝ)/6)+
      1*(288*(2*(eC*W))*CL k)*prof)/nS k) ≤ A2 k*W+e2 k*prof*W := by
    have hDB : 0 ≤ Dχ/Bk k := div_nonneg hDχ0 (by linarith [hB1 k])
    calc ((nS k:ℝ)*εS k)^2*((6/5*((Dχ/Bk k+0*1)/nS k*(288*(2*(eC*W))*CL k))*(1+nS k*r)^((5:ℝ)/6)+
          1*(288*(2*(eC*W))*CL k)*prof)/nS k)
        = ((nS k:ℝ)*εS k^2)*(6/5*(Dχ/Bk k)*(576*eC*CL k)*((1+(nS k:ℝ)*r)^((5:ℝ)/6)/nS k))*W+
          ((nS k:ℝ)*εS k^2)*(576*eC*CL k)*prof*W := by field_simp; ring
      _ ≤ ℓ1*(6/5*(Dχ/Bk k)*(576*eC*CL k)*((1+Bk k)*(nS k:ℝ)^(-(1/6:ℝ))))*W+ℓ1*(576*eC*CL k)*prof*W := by
          have hq : 0 ≤ 6/5*(Dχ/Bk k)*(576*eC*CL k)*((1+(nS k:ℝ)*r)^((5:ℝ)/6)/nS k) :=
            mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg (by
              have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (nS k)) hr.1; linarith) _) (Nat.cast_nonneg _))
          gcongr
      _ = A2 k*W+e2 k*prof*W := by simp only [hA2d,he2d]
  -- term 3
  have t3 : 2*(βD k*(eC*W)) ≤ A3 k*W := le_of_eq (by simp only [hA3d]; ring)
  -- term 4
  have t4 : |testChi (testB (nS k)) r*((nS k:ℝ)*εS k^2)| *(2*(eC*W*(εS k*rg 0*Cr))) ≤ A4 k*W := by
    rw [abs_mul,abs_of_nonneg hb0]
    have hχ1 : |testChi (testB (nS k)) r| * ((nS k:ℝ)*εS k^2) ≤ ℓ1 :=
      (mul_le_mul_of_nonneg_right hχr hb0).trans (by linarith)
    calc |testChi (testB (nS k)) r| * ((nS k:ℝ)*εS k^2)*(2*(eC*W*(εS k*rg 0*Cr)))
        = (|testChi (testB (nS k)) r| * ((nS k:ℝ)*εS k^2))*(2*(eC*(εS k*rg 0*Cr)))*W := by ring
      _ ≤ ℓ1*(2*(eC*(εS k*ρm k*Cr)))*W := by gcongr
      _ = A4 k*W := by simp only [hA4d]
  have tot : (A1 k+A2 k+A3 k+A4 k+e2 k*prof)*W=A1 k*W+(A2 k*W+e2 k*prof*W)+A3 k*W+A4 k*W := by ring
  rw [tot]
  linarith

end
end SlabHeat3D
