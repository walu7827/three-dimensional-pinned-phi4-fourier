import SlabHeat3D.M4GradeRestSeq
import SlabHeat3D.M4LocRdSeq
import SlabHeat3D.M4LastRdSeq
import SlabHeat3D.M4GramSeq
import SlabHeat3D.M4ReadCont

/-!
# M4: the middle grades of the read trial, along the sequence

Read-back item 2 (`mid_grade_seq`): `∑_{i<m}∫_0^{B_*}|A_i+G_i+L_{i+1}|\le e_k(‖x‖_-+‖Π_W𝒦^*x‖_-)+mB_*σ`,
`e` exponentially small, where `σ` bounds the selected-drift reading of each level. Per level and slab
this is `grade_trial` with `D_{mm}=`star194 and the cut `T_*`; its inputs: the errors of `grade_full`
and the descent (`grade_rest_seq`), the localization `B_1` (`loc_rd_seq`), the last insertion `B_2`
(`last_rd_seq`) and the Gram term `B_G` (`gram_seq`). The integral over `r\le B_*\le1+k` and the sum over
`i<m\le34(1+k)` cost two linear factors (`ExpSmall.mul_lin`).
-/

namespace SlabHeat3D
open Filter Topology Finset Set MeasureTheory FiniteMin Matrix Tensor EulerSum
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {nS : ℕ → ℕ}

set_option maxHeartbeats 16000000 in
/-- **The middle grades along the sequence**, with the selected drift kept as `σ`. -/
theorem mid_grade_seq (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ} (hℓ : 0<ℓ)
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps 1 C0 (nS k) (a k) (τ k) (z k)) {Cd : ℝ} (hCd : 0 ≤ Cd)
    {c : ℝ} (hc : 0 ≤ c) :
    ∃ e : ℕ → ℝ,ExpSmall nS e ∧ ∀ᶠ k in atTop,
      ∀ C : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,
      ∀ (hχ : Continuous (testChi (testB (nS k)))),
      SlotSymmetric (matSlot C) → ‖(WithLp.toLp 2 (matSlot C) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 →
      ∀ (rg : ℕ → ℝ) (Og : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ] (Phase (nS k) (MS k) → ℂ))
        (Eg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) ≃ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1))
        (Qg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1)),
      (∀ j,j ≤ mTest (nS k)+3 → DiagonalGradeEstimate (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 1 (εS k)
        (rg j) (Og j) (Eg j) (Qg j)) →
      (∀ j,0 ≤ rg j) → (∀ j,rg j ≤ Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4)) →
      ∀ (x : gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1)))
        (h : ∀ j,SlotArray (SlabCoord (Site (nS k) (MS k))) (2*j+2)) (hh : ∀ j,SlotSymmetric (h j))
        (exc : ∀ j (hj : j ≤ mStar (nS k)),
          (slotObservable one_pos zero_le_one (hε0 k) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
            (h j)).val=((grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨j+1,by omega⟩ x :
              gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1))) :
                MeasureTheory.Lp ℝ 2 (gibbs (nS k) (MS k) 1 1 (εS k)))) {σ : ℝ},
      (∀ i < mTest (nS k),∀ r ∈ Icc 0 (testB (nS k)),|3*(nS k:ℝ)*εS k*(((2*(i+1)+2).factorial:ℝ)*∑ t,h (i+1) t*
        ((Eg (i+1) ⟨selectedDrift (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
          (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹
          (symC _ (sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k)
            (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) i r))).val,
          fun p t => selected_drift_symmetric _ _ (symC _ (sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2)
            (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k))
            i r))).2 p t⟩).val t).re)| ≤ σ) →
      ∑ i ∈ range (mTest (nS k)),(∫ r in (0)..testB (nS k),|lvA (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
          (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg Qg h i+
        lvG (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
          (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg h i+
        lvL (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
          (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg h (i+1)|) ≤
        e k*(‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖+
          ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c
            (projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
              (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x))‖)+
        (mTest (nS k):ℝ)*(testB (nS k)*σ) := by
  classical
  obtain ⟨er,her,hrev⟩ := grade_rest_seq nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat hCd hc
  obtain ⟨e1,he1,hlev⟩ := loc_rd_seq nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat hc
  obtain ⟨e2,he2,hlast⟩ := last_rd_seq nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat hc
  obtain ⟨eG,heG,hgev⟩ := gram_seq nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat hc
  set f : ℕ → ℝ := fun k => |er k|+|e1 k|+|e2 k|+|eG k| with hfd
  have hf : ExpSmall nS f :=
    (((her.mono (Eventually.of_forall fun k => (abs_abs _).le)).add hn
      (he1.mono (Eventually.of_forall fun k => (abs_abs _).le))).add hn
      (he2.mono (Eventually.of_forall fun k => (abs_abs _).le))).add hn
      ((heG.expSmall hn).mono (Eventually.of_forall fun k => (abs_abs _).le))
  refine ⟨fun k => (mTest (nS k):ℝ)*(((cutDegree (nS k):ℝ)+1)*f k),?_,?_⟩
  · refine (hf.mul_lin hn (C:=1) zero_le_one (Eventually.of_forall fun k => by
      rw [abs_of_nonneg (by positivity)]; linarith)).mul_lin hn (C:=34) (by norm_num)
      (Eventually.of_forall fun k => by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact mTest_lin _)
  -- the eventual facts
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := le_trans (by have := hε0 0; positivity) (hnε1 0)
  have hεN : Negl nS εS := negl_eps hn hℓ10 hnε1
  have cρ : Coarse nS (fun k => Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4)) :=
    (coarse_mStar_exp nS hn hCd).mono (Eventually.of_forall fun k => by
      rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
      refine exp_mono_le hCd le_rfl (Nat.cast_nonneg _) ?_
      have := mTest_le (nS k); push_cast; exact_mod_cast (by omega : mTest (nS k)+3 ≤ mStar (nS k)+1))
  have e3 : ∀ᶠ k in atTop,εS k*Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4) ≤ 1/2 :=
    ((hεN.mul_coarse hn cρ).tendsto hn).eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [hrev,hlev,hlast,hgev,e3] with k hrk hlk hlak hgk hερ
  intro C hχ hCs hC1 rg Og Eg Qg hD hrg0 hrgle x h hh exc σ hσ
  set L := ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖ with hLd
  set LP := ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c
            (projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
              (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x))‖
    with hLPd
  have hL0 : 0 ≤ L := norm_nonneg _
  have hLP0 : 0 ≤ LP := norm_nonneg _
  have hT0 : 0 ≤ Tst (nS k) := by unfold Tst; positivity
  have hB0 : 0 ≤ testB (nS k) := zero_le_one.trans (one_le_testB _)
  have hBk : testB (nS k) ≤ (cutDegree (nS k):ℝ)+1 := testB_le _
  -- one level, one slab
  have hpt : ∀ i < mTest (nS k),∀ r ∈ Icc 0 (testB (nS k)),|lvA (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
          (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg Qg h i+
        lvG (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
          (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg h i+
        lvL (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
          (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg h (i+1)| ≤ f k*(L+LP)+σ := by
    intro i hi r hr
    have hmS : i+1 ≤ mStar (nS k) := by have := mTest_le (nS k); omega
    have hεr0 : 0 ≤ εS k*rg (i+1) := mul_nonneg (hε0 k) (hrg0 _)
    have hεr : εS k*rg (i+1) ≤ 1/2 := le_trans (mul_le_mul_of_nonneg_left (hrgle _) (hε0 k)) hερ
    obtain ⟨eD,hd,hrest⟩ := hrk C hχ hCs hC1 i hi r hr rg Og Eg Qg hD hrg0 hrgle x h (hh _) (exc (i+1) hmS)
    have l1 := hlk C hCs hC1 i hi.le r hr (hD (i+1) (by omega)) hεr0 hεr x h hh exc
    have l2 := hlak C hCs hC1 i hi.le r hr (hD (i+1) (by omega)) hεr0 hεr x h hh exc
    have lG := hgk C hχ hCs hC1 i hi r hr (rg (i+1)) (Og (i+1)) (Eg (i+1)) (Qg (i+1)) (hD (i+1) (by omega)) hεr x (h (i+1)) (hh _)
      (exc (i+1) hmS)
    have key := grade_trial (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
      (testChi (testB (nS k))) C hχ (Pstar (nS k)) r i hT0 rfl rg hεr0 Og Eg Qg (fun j hj => hD j (by omega)) h (hh _)
      (star194 (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 (εS k)) hd
      le_rfl le_rfl (hσ i hi r hr) lG
    unfold restSum at hrest
    have hB12 := add_le_add l1 l2
    rw [← mul_add] at hB12
    have a1 : e1 k*(L+LP) ≤ |e1 k| *(L+LP) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have a2 : e2 k*L ≤ |e2 k| *(L+LP) := le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hL0)
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    have a3 : er k*L ≤ |er k| *(L+LP) := le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hL0)
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    have a4 : eG k*L ≤ |eG k| *(L+LP) := le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hL0)
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    have ef : f k*(L+LP)=|er k| *(L+LP)+|e1 k| *(L+LP)+|e2 k| *(L+LP)+|eG k| *(L+LP) := by simp only [f]; ring
    rw [ef]
    refine key.trans ?_
    linarith
  -- integrate and sum
  have hint : ∀ i < mTest (nS k),(∫ r in (0)..testB (nS k),|lvA (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
          (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg Qg h i+
        lvG (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
          (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg h i+
        lvL (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
          (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg h (i+1)|) ≤
      testB (nS k)*(f k*(L+LP)+σ) := by
    intro i hi
    have hcL := (((lvA_cont (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) Eg Qg h i).add
      (lvG_cont (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) Eg h i)).add
      (lvL_cont (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) Eg h (i+1))).abs
    refine (intervalIntegral.integral_mono_on hB0 (hcL.intervalIntegrable _ _) intervalIntegrable_const
      (hpt i hi)).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  refine (sum_le_sum fun i hi => hint i (mem_range.1 hi)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have hf0 : 0 ≤ f k := by simp only [f]; positivity
  have : testB (nS k)*(f k*(L+LP)) ≤ ((cutDegree (nS k):ℝ)+1)*f k*(L+LP) := by
    have := mul_le_mul_of_nonneg_right hBk (show 0 ≤ f k*(L+LP) by positivity); linarith
  have hm0 : (0:ℝ) ≤ mTest (nS k) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left this hm0
  show (mTest (nS k):ℝ)*(testB (nS k)*(f k*(L+LP)+σ)) ≤
    (mTest (nS k):ℝ)*(((cutDegree (nS k):ℝ)+1)*f k)*(L+LP)+(mTest (nS k):ℝ)*(testB (nS k)*σ)
  nlinarith

end
end SlabHeat3D
