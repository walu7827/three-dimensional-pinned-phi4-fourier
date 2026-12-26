import SlabHeat3D.M4ZReadSeq
import SlabHeat3D.M4GradeSmall
import SlabHeat3D.M4DampSum
import SlabHeat3D.M4PairRead

/-!
# M4: the Gram term of a middle grade, read by the test

Read-back item 2, the input `B_G` of `grade_trial`: `3ε\,nε\,j'!⟨\mathcal R h_{i+1},\mathcal G Z_{i+1}⟩`,
`\mathcal G` the all-pairs term (growing.tex, le:gr-identities). By Cauchy–Schwarz (`sum_re_le_cLength`)
it is at most the length of `\mathcal GZ_{i+1}`, which is `\le(k+1)^2(1+1/ν)^2β` by the readings of
`Z_{i+1}` (`allPairs_read`), and the coefficient `j'!|\mathcal Rh|` is `\le w_{i+1}\,c_{\rm raise}\sqrt2N`
(`raise_sqrt_le`, `test_coef_le`). `gram_rd_le`: the bound on one slab. `gram_seq`: along the test
sequence, with `β` the negligible readings of `zread_seq`, the term is `\le e_k‖x‖_-` with `e` negligible.
-/

namespace SlabHeat3D
open Finset FiniteMin Matrix Tensor Filter Topology Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace

/-- Cauchy–Schwarz for a real reading of complex slots. -/
theorem sum_re_le_cLength {ι : Type*} [Fintype ι] (g : ι → ℝ) (v : ι → ℂ) :
    |∑ t,g t*(v t).re| ≤ Real.sqrt (∑ t,g t^2)*cLength v := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ t,|g t*(v t).re| = ∑ t,|g t| * |(v t).re| := sum_congr rfl fun t _ => abs_mul _ _
  rw [h1]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  have e1 : ∑ t,|g t|^2=∑ t,g t^2 := sum_congr rfl fun t _ => sq_abs _
  rw [e1]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sum_le_sum fun t _ => ?_)) (Real.sqrt_nonneg _)
  rw [sq_abs]
  have := Complex.abs_re_le_norm (v t)
  have h0 := abs_nonneg (v t).re
  rw [← sq_abs]; exact pow_le_pow_left₀ h0 this 2

section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "H" => MeasureTheory.Lp ℝ 2 (gibbs n M 1 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) one_pos zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "LAMI" => lamInvV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "O" => slotObservable one_pos zero_le_one hε

set_option maxHeartbeats 4000000 in
/-- **The Gram term of a middle grade on one slab.** -/
theorem gram_rd_le (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ) (m i : ℕ) (hi : i+1 ≤ m) (c : ℝ)
    (rg : ℝ) {Og : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Ph → ℂ)} {Eg Qg}
    (hD : DiagonalGradeEstimate (U) 1 1 ε rg Og Eg Qg) (hεr : ε*rg ≤ 1/2)
    (x : PS (2*(m+1))) (h : SlotArray J (2*(i+1)+2)) (hh : SlotSymmetric h)
    (eh : (O (U) h).val=((GR m ⟨i+1+1,by omega⟩ x : PS (2*(m+1))) : H)) {β : ℝ} (hb : 0 ≤ β)
    (read : ∀ {d : ℕ} (e : MarkLayout (2*(i+1)+4) d) (u v : Equiv.Perm I) (ic c' : Bool),
      cLength (EulerSum.read193 ![u,v] (U) 0 e ![ic,c']
        (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P (i+1) r))).val) ≤ β) :
    |3*ε*(((n:ℝ)*ε)*(((2*(i+2)+2).factorial:ℝ)*∑ t,slotRaise (U)⁻¹ h t*
      ((allPairs (U)⁻¹ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P (i+1) r))).val) t).re))| ≤
      |3*ε*((n:ℝ)*ε)| *(facW (i+1)*raiseCost 1 (2*(i+1)+1)*(Real.sqrt 2*(Real.exp (c*((i+2:ℕ):ℝ))*‖LAMI m c x‖))*
        (((2*(i+1)+4:ℕ):ℝ)^2*((1+1/1)^2*β))) := by
  set K := symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P (i+1) r)) with hKd
  have hN : ‖(slotObservable one_pos zero_le_one hε (d:=2*(i+1)) (U) h).val‖ ≤
      Real.exp (c*((i+2:ℕ):ℝ))*‖LAMI m c x‖ := by
    have := grV_le_lamI one_pos zero_le_one hε m c ⟨i+1+1,by omega⟩ x
    have e : ‖(slotObservable one_pos zero_le_one hε (d:=2*(i+1)) (U) h).val‖=
        ‖(GR m ⟨i+1+1,by omega⟩ x : PS (2*(m+1)))‖ := by
      rw [show (slotObservable one_pos zero_le_one hε (d:=2*(i+1)) (U) h).val=_ from eh]; rfl
    rw [e]; convert this using 3
  have hN0 : 0 ≤ Real.exp (c*((i+2:ℕ):ℝ))*‖LAMI m c x‖ := by positivity
  have hcoef := test_coef_le hε hD hεr hh hN
  have hrs := raise_sqrt_le hε hs (d:=2*(i+1)+1) h
  have hap := allPairs_read one_pos zero_le_one hε hs (k:=2*(i+1)+3) K.val hb
    (fun e u v ic c' => read e u v ic c')
  have hcs := sum_re_le_cLength (slotRaise (U)⁻¹ h) (allPairs (U)⁻¹ K.val)
  have hfac : (((2*(i+2)+2).factorial:ℝ)) = facW (i+1)*Real.sqrt ((2*(i+1)+1+3).factorial:ℝ) := by
    unfold facW
    rw [show 2*(i+1)+4=2*(i+2)+2 by ring,← Real.sqrt_mul (by positivity),Real.sqrt_mul_self (by positivity)]
  have hR0 : 0 ≤ raiseCost 1 (2*(i+1)+1) := Real.sqrt_nonneg _
  have hfW := (facW_pos (i+1)).le
  have hF0 : (0:ℝ) ≤ ((2*(i+2)+2).factorial:ℝ) := by positivity
  set S := ∑ t,slotRaise (U)⁻¹ h t*((allPairs (U)⁻¹ K.val) t).re with hSd
  set N' := Real.exp (c*((i+2:ℕ):ℝ))*‖LAMI m c x‖
  have hap' : cLength (allPairs (U)⁻¹ K.val) ≤ ((2*(i+1)+4:ℕ):ℝ)^2*((1+1/1)^2*β) := hap
  have hL0 : 0 ≤ cLength (allPairs (U)⁻¹ K.val) := Real.sqrt_nonneg _
  have hS : ((2*(i+2)+2).factorial:ℝ)*|S| ≤
      facW (i+1)*raiseCost 1 (2*(i+1)+1)*(Real.sqrt 2*N')*(((2*(i+1)+4:ℕ):ℝ)^2*((1+1/1)^2*β)) := by
    calc ((2*(i+2)+2).factorial:ℝ)*|S|
        ≤ ((2*(i+2)+2).factorial:ℝ)*(Real.sqrt (∑ t,slotRaise (U)⁻¹ h t^2)*cLength (allPairs (U)⁻¹ K.val)) :=
          mul_le_mul_of_nonneg_left hcs hF0
      _ = facW (i+1)*(Real.sqrt ((2*(i+1)+1+3).factorial:ℝ)*Real.sqrt (∑ t,slotRaise (U)⁻¹ h t^2))*
          cLength (allPairs (U)⁻¹ K.val) := by rw [hfac]; ring
      _ ≤ facW (i+1)*(raiseCost 1 (2*(i+1)+1)*(Real.sqrt ((2*(i+1)+1+1).factorial:ℝ)*Real.sqrt (∑ t,h t^2)))*
          cLength (allPairs (U)⁻¹ K.val) := by gcongr
      _ ≤ facW (i+1)*(raiseCost 1 (2*(i+1)+1)*(Real.sqrt 2*N'))*(((2*(i+1)+4:ℕ):ℝ)^2*((1+1/1)^2*β)) := by
          gcongr
      _ = _ := by ring
  rw [show 3*ε*(((n:ℝ)*ε)*(((2*(i+2)+2).factorial:ℝ)*S))=(3*ε*((n:ℝ)*ε))*(((2*(i+2)+2).factorial:ℝ)*S) by ring,
    abs_mul,abs_mul (((2*(i+2)+2).factorial:ℝ)),abs_of_nonneg hF0]
  exact mul_le_mul_of_nonneg_left hS (abs_nonneg _)

end

variable {nS : ℕ → ℕ}

/-- `e^{c(m_{\rm test}+1)}` is coarse. -/
theorem coarse_exp_mTest (hn : Tendsto nS atTop atTop) {c : ℝ} (hc : 0 ≤ c) :
    Coarse nS (fun k => Real.exp (c*((mTest (nS k):ℝ)+1))) := by
  refine (coarse_mStar_exp nS hn hc).mono (Eventually.of_forall fun k => ?_)
  rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc)
  have h1 : ((mTest (nS k):ℝ)+1) ≤ (mStar (nS k):ℝ)+1 := by
    have := mTest_le (nS k); have : (mTest (nS k):ℝ)+4 ≤ mStar (nS k) := by exact_mod_cast this
    linarith
  have h2 : (1:ℝ) ≤ (mStar (nS k):ℝ)+1 := by have := Nat.cast_nonneg (α:=ℝ) (mStar (nS k)); linarith
  calc ((mTest (nS k):ℝ)+1) ≤ (mStar (nS k):ℝ)+1 := h1
    _ = ((mStar (nS k):ℝ)+1)^1 := (pow_one _).symm
    _ ≤ ((mStar (nS k):ℝ)+1)^4 := pow_le_pow_right₀ h2 (by norm_num)

theorem raiseCost_le (d : ℕ) : raiseCost 1 d ≤ ((d:ℝ)+3)^2 := by
  unfold raiseCost
  rw [Real.sqrt_le_left (by positivity)]
  have h0 : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have : ((d:ℝ)+1)^2*((d:ℝ)+2)*((d:ℝ)+3) ≤ (((d:ℝ)+3)^2)^2 := by nlinarith [sq_nonneg ((d:ℝ)+1)]
  simpa using this

set_option maxHeartbeats 16000000 in
/-- **The Gram term of a middle grade along the test sequence.** -/
theorem gram_seq (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ}
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps 1 C0 (nS k) (a k) (τ k) (z k)) {c : ℝ} (hc : 0 ≤ c) :
    ∃ eG : ℕ → ℝ,Negl nS eG ∧ ∀ᶠ k in atTop,
      ∀ C : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,
      ∀ (hχ : Continuous (testChi (testB (nS k)))),
      SlotSymmetric (matSlot C) → ‖(WithLp.toLp 2 (matSlot C) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 →
      ∀ i,∀ hi : i < mTest (nS k),∀ r ∈ Icc 0 (testB (nS k)),
      ∀ (rg : ℝ) (Og : symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*(i+1)+1+1) →ₗ[ℂ] (Phase (nS k) (MS k) → ℂ))
        (Eg Qg),
      DiagonalGradeEstimate (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 1 (εS k) rg Og Eg Qg →
      εS k*rg ≤ 1/2 →
      ∀ (x : gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1)))
        (h : SlotArray (SlabCoord (Site (nS k) (MS k))) (2*(i+1)+2)) (_ : SlotSymmetric h)
        (_ : (slotObservable one_pos zero_le_one (hε0 k) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
            h).val=((grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨i+1+1,by
              have := mTest_le (nS k); have := hi; omega⟩ x :
              gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1))) :
                MeasureTheory.Lp ℝ 2 (gibbs (nS k) (MS k) 1 1 (εS k)))),
      |3*εS k*(((nS k:ℝ)*εS k)*(((2*(i+2)+2).factorial:ℝ)*∑ t,slotRaise
        (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ h t*
        ((allPairs (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹
          (symC _ (sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
            (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) (i+1) r))).val) t).re))| ≤
        eG k*‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖ := by
  classical
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  obtain ⟨βS,hβN,hβ0,hβev⟩ := zread_seq one_pos nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat
  set mk : ℕ → ℝ := fun k => (mTest (nS k):ℝ)
  have hmk : Coarse nS mk := coarse_mTest hn
  have hfw : Coarse nS (fun k => facW (mTest (nS k))) :=
    coarse_facW hn _ (Eventually.of_forall fun k => by have := mTest_le (nS k); omega)
  have hrc : Coarse nS (fun k => (2*mk k+1+3)^2) :=
    (((((Coarse.const hn 2).mul hn hmk).add hn (Coarse.const hn 1)).add hn (Coarse.const hn 3)).pow hn 2)
  have hdg : Coarse nS (fun k => (2*mk k+4)^2) :=
    ((((Coarse.const hn 2).mul hn hmk).add hn (Coarse.const hn 4)).pow hn 2)
  refine ⟨fun k => |3*ℓ1| *(facW (mTest (nS k))*(2*mk k+1+3)^2*(Real.sqrt 2*Real.exp (c*(mk k+1)))*
      ((2*mk k+4)^2*((1+1/1)^2*βS k))),?_,?_⟩
  · refine (hβN.mul_coarse hn ((Coarse.const hn (|3*ℓ1|)).mul hn ((((hfw.mul hn hrc).mul hn
      ((Coarse.const hn (Real.sqrt 2)).mul hn (coarse_exp_mTest hn hc))).mul hn hdg).mul hn
      (Coarse.const hn ((1+1/1)^2))))).mono (Eventually.of_forall fun k => le_of_eq ?_)
    congr 1; ring
  filter_upwards [hβev] with k hβk
  intro C hχ hCs hC1 i hi r hr rg Og Eg Qg hD hεr x h hh eh
  have hZ := zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
    (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) (i+1) r
  have key := gram_rd_le (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
    (testChi (testB (nS k))) C hχ (Pstar (nS k)) r (mStar (nS k)) i (by have := mTest_le (nS k); omega) c rg hD hεr
    x h hh eh (hβ0 k) (fun e u v ic c' => hβk (WithLp.toLp 2 (matSlot C)) hCs hC1 (i+1) hi r hr hZ e u v ic c')
  refine key.trans ?_
  have hb0 : |3*εS k*((nS k:ℝ)*εS k)| ≤ |3*ℓ1| := by
    rw [show 3*εS k*((nS k:ℝ)*εS k)=3*((nS k:ℝ)*εS k^2) by ring,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hnε1 k) (by norm_num)).trans (le_abs_self _)
  have hL0 := norm_nonneg (lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x)
  have hi' : (i:ℝ)+1 ≤ mk k := by simp only [mk]; exact_mod_cast hi
  have h1 : facW (i+1) ≤ facW (mTest (nS k)) := facW_mono hi
  have h2 : raiseCost 1 (2*(i+1)+1) ≤ (2*mk k+1+3)^2 := (raiseCost_le _).trans (by
    push_cast; have : (0:ℝ) ≤ 2*(i:ℝ)+5 := by positivity
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have h3 : Real.exp (c*((i+2:ℕ):ℝ)) ≤ Real.exp (c*(mk k+1)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by push_cast; linarith) hc)
  have h4 : (((2*(i+1)+4:ℕ):ℝ))^2 ≤ (2*mk k+4)^2 := by
    push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hR0 : 0 ≤ raiseCost 1 (2*(i+1)+1) := Real.sqrt_nonneg _
  have hfW := (facW_pos (i+1)).le
  have hβ := hβ0 k
  calc |3*εS k*((nS k:ℝ)*εS k)| *(facW (i+1)*raiseCost 1 (2*(i+1)+1)*(Real.sqrt 2*(Real.exp (c*((i+2:ℕ):ℝ))*
        ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖))*
        (((2*(i+1)+4:ℕ):ℝ)^2*((1+1/1)^2*βS k)))
      ≤ |3*ℓ1| *(facW (mTest (nS k))*(2*mk k+1+3)^2*(Real.sqrt 2*(Real.exp (c*(mk k+1))*
        ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖))*
        ((2*mk k+4)^2*((1+1/1)^2*βS k))) := by
          gcongr
          · exact mul_nonneg (mul_nonneg (facW_pos _).le (sq_nonneg _))
              (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le hL0))
          · exact mul_nonneg (facW_pos _).le (sq_nonneg _)
          · exact (facW_pos _).le
    _ = _ := by ring

end
end SlabHeat3D
