import SlabHeat3D.M4MidGradeSeq
import SlabHeat3D.M4GradeTopSeq
import SlabHeat3D.M4FirstSeq
import SlabHeat3D.M4SelSeq
import SlabHeat3D.M4DampAt
import SlabHeat3D.M4TopRiseSeq
import SlabHeat3D.M4ResInt
import SlabHeat3D.M4LamNorm
import SlabHeat3D.M4Sel0Seq

/-!
# M4: the read-back residual along the sequence

`read_seq` assembles the five items of the read-back (`residual_int_le`): the first grade
(`first_seq`, integrated against its profile), the middle grades (`mid_grade_seq`), the top grade
(`grade_top_seq`), the artificial damping (`damp_item_seq`, which fixes a small grade weight `c`) and
the last rise (`top_rise_seq`). The selected-drift reading of every level enters the middle and top
grades as `σ`; for `0<i` it is `sel_seq`, and the level `i=0` is the hypothesis `hsel0`, in the same form.
The norms `N` in the selected drift are paid by `‖x‖,‖Π_W𝒦^*x‖\le(m_*+2)e^{c(m_*+1)}‖\cdot‖_-`
(`norm_le_lamI`) and `‖O_{j}h\|\le e^{c(m_*+2)}‖x‖_-` (`grV_le_lamI`), a coarse factor.
-/

namespace SlabHeat3D
open Filter Topology Finset Set MeasureTheory FiniteMin Matrix Tensor EulerSum
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {nS : ℕ → ℕ}

/-- The coarse factor of the selected-drift norms. -/
theorem coarse_selN (hn : Tendsto nS atTop atTop) {c : ℝ} (hc : 0 ≤ c) :
    Coarse nS (fun k => ((mStar (nS k)+3:ℕ):ℝ)*Real.exp (c*((mStar (nS k)+2:ℕ):ℝ))) := by
  refine (coarse_mStar_exp nS hn (C:=2*(c+1)) (by positivity)).mono (Eventually.of_forall fun k => ?_)
  rw [abs_of_nonneg (by positivity),abs_of_pos (Real.exp_pos _)]
  have hM1 : (1:ℝ) ≤ (mStar (nS k):ℝ)+1 := by have := Nat.cast_nonneg (α:=ℝ) (mStar (nS k)); linarith
  have h4 : (mStar (nS k):ℝ)+1 ≤ ((mStar (nS k):ℝ)+1)^4 := le_self_pow₀ hM1 (by norm_num)
  have e1 : ((mStar (nS k)+3:ℕ):ℝ) ≤ Real.exp (((mStar (nS k)+2:ℕ):ℝ)) := by
    have := Real.add_one_le_exp (((mStar (nS k)+2:ℕ):ℝ)); push_cast at this ⊢; linarith
  calc ((mStar (nS k)+3:ℕ):ℝ)*Real.exp (c*((mStar (nS k)+2:ℕ):ℝ))
      ≤ Real.exp (((mStar (nS k)+2:ℕ):ℝ))*Real.exp (c*((mStar (nS k)+2:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
    _ = Real.exp ((c+1)*((mStar (nS k)+2:ℕ):ℝ)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        push_cast
        have : (mStar (nS k):ℝ)+2 ≤ 2*((mStar (nS k):ℝ)+1)^4 := by linarith
        nlinarith

set_option maxHeartbeats 64000000 in
/-- **The read-back residual along the sequence**, given the selected drift of the first level. -/
theorem read_seq (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ} (hℓ : 0<ℓ)
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps 1 C0 (nS k) (a k) (τ k) (z k)) {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hsel0 : ∃ e0 : ℕ → ℝ,Negl nS e0 ∧ ∀ᶠ k in atTop,
      ∀ C : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,
      SlotSymmetric (matSlot C) → ‖(WithLp.toLp 2 (matSlot C) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 →
      ∀ r ∈ Icc 0 (testB (nS k)),
      ∀ (Eg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) ≃ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1))
        {ρ : ℝ} {O : symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*(0+1)+1+1) →ₗ[ℂ]
          (Phase (nS k) (MS k) → ℂ)} {Q},
      DiagonalGradeEstimate (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 1 (εS k) ρ O (Eg (0+1)) Q →
      0 ≤ εS k*ρ → εS k*ρ ≤ 1/2 → ρ ≤ Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4) →
      ∀ (x : gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1)))
        (h : ∀ j,SlotArray (SlabCoord (Site (nS k) (MS k))) (2*j+2)) (_ : ∀ j,SlotSymmetric (h j))
        (_ : ∀ j (hj : j ≤ mStar (nS k)),
          (slotObservable one_pos zero_le_one (hε0 k) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
            (h j)).val=((grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨j+1,by omega⟩ x :
              gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1))) :
                MeasureTheory.Lp ℝ 2 (gibbs (nS k) (MS k) 1 1 (εS k)))) {N : ℝ},
      ‖(slotObservable one_pos zero_le_one (hε0 k) (d:=2*(0+1)) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (h (0+1))).val‖ ≤ N →
      ‖x‖+‖projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
          (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x)‖ ≤ N →
      |3*(nS k:ℝ)*εS k*(((2*(0+1)+2).factorial:ℝ)*∑ t,h (0+1) t*((Eg (0+1) ⟨selectedDrift (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹
        (symC _ (sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C (testChi_cont _) (Pstar (nS k)) 0 r))).val,
        fun p t => selected_drift_symmetric _ _ (symC _ (sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C (testChi_cont _) (Pstar (nS k)) 0 r))).2 p t⟩).val t).re)| ≤ e0 k*N) :
    ∃ c2 : ℝ,0<c2 ∧ ∀ c : ℝ,0<c → c<c2 → ∃ e : ℕ → ℝ,ExpSmall nS e ∧ ∀ᶠ k in atTop,
      ∀ C : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,
      ∀ (hχ : Continuous (testChi (testB (nS k)))),
      (∀ a b,C a b=C b a) → ‖(WithLp.toLp 2 (matSlot C) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 →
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
                MeasureTheory.Lp ℝ 2 (gibbs (nS k) (MS k) 1 1 (εS k)))),
      ∫ r in (0)..testB (nS k),|(∑ i ∈ range (mTest (nS k)+1),levelRd (ε:=εS k) Eg Qg
          (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹
          (fun i => (zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
            (testChi (testB (nS k))) C (Pstar (nS k)) i r).ofLp)
          (fun i => (yTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
            (testChi (testB (nS k))) C (Pstar (nS k)) i r).ofLp)
          (fun i => sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k)
            (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) i r))
          (fun i => sym_of_fixed (yTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k)
            (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) i r)) h i)-
        riseRd (ε:=εS k) Eg (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹
          (fun i => (zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
            (testChi (testB (nS k))) C (Pstar (nS k)) i r).ofLp) h (mTest (nS k))-
        testChi (testB (nS k)) r*((nS k:ℝ)*εS k^2*(((2*0+2).factorial:ℝ)*∑ t,h 0 t*((Eg 0
          (symC (matSlot (dnLin one_pos zero_le_one (hε0 k) (hs k) C))
          (matSlot_symm (physical_fourth_return_symmetric one_pos zero_le_one (hε0 k) (hs k) C)))).val t).re))| ≤
        e k*(‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖+
          ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c
            (projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
              (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x))‖) := by
  classical
  obtain ⟨c2,hc2,hdamp⟩ := damp_item_seq nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat
  refine ⟨c2,hc2,fun c hcp hcc => ?_⟩
  have hc : 0 ≤ c := hcp.le
  obtain ⟨e4,he4,hd4⟩ := hdamp c hc hcc
  obtain ⟨ef,ef2,hefN,hef20,hef2N,hfirst⟩ := first_seq nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat
    (c:=c) hCd
  obtain ⟨eS,heS,hsel⟩ := sel_seq nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat hCd
  obtain ⟨e0,he0,hsel0'⟩ := hsel0
  obtain ⟨em,hem,hmid⟩ := mid_grade_seq nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat hCd hc
  obtain ⟨et,het,htop⟩ := grade_top_seq nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat hCd hc
  obtain ⟨er,her,hrise⟩ := top_rise_seq nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat hCd hc
  set g : ℕ → ℝ := fun k => ((mStar (nS k)+3:ℕ):ℝ)*Real.exp (c*((mStar (nS k)+2:ℕ):ℝ)) with hgd
  have hg : Coarse nS g := coarse_selN hn hc
  set eσ : ℕ → ℝ := fun k => (|eS k|+|e0 k|)*g k with heσd
  have heσ : Negl nS eσ :=
    ((heS.mono (Eventually.of_forall fun k => (abs_abs _).le)).add hn
      (he0.mono (Eventually.of_forall fun k => (abs_abs _).le))).mul_coarse hn hg
  have hKl : ∀ᶠ k in atTop,|(cutDegree (nS k):ℝ)+1| ≤ 1*(1+(cutDegree (nS k):ℝ)) :=
    Eventually.of_forall fun k => by rw [abs_of_nonneg (by positivity)]; linarith
  have hMl : ∀ᶠ k in atTop,|(mTest (nS k):ℝ)| ≤ 34*(1+(cutDegree (nS k):ℝ)) :=
    Eventually.of_forall fun k => by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact mTest_lin _
  set p2 : ℕ → ℝ := fun k => ef2 k*((nS k:ℝ)^(-(1/2:ℝ))+testB (nS k)*(nS k:ℝ)^(-(1/12:ℝ))) with hp2d
  refine ⟨fun k => ((cutDegree (nS k):ℝ)+1)*|ef k|+|p2 k|+|em k|+
    (mTest (nS k):ℝ)*(((cutDegree (nS k):ℝ)+1)*eσ k)+|et k|+((cutDegree (nS k):ℝ)+1)*eσ k+|e4 k|+|er k|,?_,?_⟩
  · have a1 := ((hefN.expSmall hn).mono (Eventually.of_forall fun k => (abs_abs (ef k)).le)).mul_lin hn
      zero_le_one hKl
    have a2 := (hef2N.expSmall hn).mono (Eventually.of_forall fun k => (abs_abs (p2 k)).le)
    have a3 := hem.mono (Eventually.of_forall fun k => (abs_abs (em k)).le)
    have a5 := ((heσ.expSmall hn).mul_lin hn zero_le_one hKl)
    have a4 := a5.mul_lin hn (by norm_num) hMl
    have a6 := het.mono (Eventually.of_forall fun k => (abs_abs (et k)).le)
    have a7 := he4.mono (Eventually.of_forall fun k => (abs_abs (e4 k)).le)
    have a8 := her.mono (Eventually.of_forall fun k => (abs_abs (er k)).le)
    exact ((((((a1.add hn a2).add hn a3).add hn a4).add hn a6).add hn a5).add hn a7).add hn a8
  -- the eventual facts
  have cρ : Coarse nS (fun k => Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4)) :=
    (coarse_mStar_exp nS hn hCd).mono (Eventually.of_forall fun k => by
      rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
      refine exp_mono_le hCd le_rfl (Nat.cast_nonneg _) ?_
      have := mTest_le (nS k); push_cast; exact_mod_cast (by omega : mTest (nS k)+3 ≤ mStar (nS k)+1))
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := le_trans (by have := hε0 0; positivity) (hnε1 0)
  have hεN : Negl nS εS := negl_eps hn hℓ10 hnε1
  have e3 : ∀ᶠ k in atTop,εS k*Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4) ≤ 1/2 :=
    ((hεN.mul_coarse hn cρ).tendsto hn).eventually (Iic_mem_nhds (by norm_num))
  have hn1 : ∀ᶠ k in atTop,(1:ℝ) ≤ nS k :=
    (tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_ge_atTop 1)
  filter_upwards [hd4,hfirst,hsel,hsel0',hmid,htop,hrise,e3,hn1] with k hdk hfk hsk hs0k hmk htk hrk hερ hnk
  intro C hχ hC hC1 rg Og Eg Qg hD hrg0 hrgle x h hh exc
  have hCs : SlotSymmetric (matSlot C) := matSlot_symm hC
  have hεr0 : ∀ j,0 ≤ εS k*rg j := fun j => mul_nonneg (hε0 k) (hrg0 j)
  have hεr : ∀ j,εS k*rg j ≤ 1/2 := fun j => le_trans (mul_le_mul_of_nonneg_left (hrgle j) (hε0 k)) hερ
  set L := ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖ with hLd
  set LP := ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c
            (projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
              (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x))‖
    with hLPd
  have hL0 : 0 ≤ L := norm_nonneg _
  have hLP0 : 0 ≤ LP := norm_nonneg _
  have hg0 : 0 ≤ g k := by simp only [g]; positivity
  have hB0 : 0 ≤ testB (nS k) := zero_le_one.trans (one_le_testB _)
  have hBk : testB (nS k) ≤ (cutDegree (nS k):ℝ)+1 := testB_le _
  -- the norms of the selected drift
  have hexp1 : Real.exp (c*((mStar (nS k)+1:ℕ):ℝ)) ≤ Real.exp (c*((mStar (nS k)+2:ℕ):ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by push_cast; linarith) hc)
  have hxN : ‖x‖+‖projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
      (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x)‖ ≤
      g k*(L+LP) := by
    have n1 := norm_le_lamI one_pos zero_le_one (hε0 k) (mStar (nS k)) hc x
    have n2 := norm_le_lamI one_pos zero_le_one (hε0 k) (mStar (nS k)) hc
      (projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
        (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x))
    have hcf : ((mStar (nS k)+2:ℕ):ℝ)*Real.exp (c*((mStar (nS k)+1:ℕ):ℝ)) ≤ g k := by
      simp only [g]
      exact mul_le_mul (by push_cast; linarith) hexp1 (Real.exp_pos _).le (by positivity)
    have := mul_le_mul_of_nonneg_right hcf hL0
    have := mul_le_mul_of_nonneg_right hcf hLP0
    rw [← hLd] at n1; rw [← hLPd] at n2
    nlinarith
  have hON : ∀ i,i+1 ≤ mStar (nS k) →
      ‖(slotObservable one_pos zero_le_one (hε0 k) (d:=2*(i+1))
        (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (h (i+1))).val‖ ≤ g k*(L+LP) := by
    intro i hi
    have hmS : i+1+1 < mStar (nS k)+2 := by omega
    have := grV_le_lamI one_pos zero_le_one (hε0 k) (mStar (nS k)) c ⟨i+1+1,hmS⟩ x
    have e : ‖(slotObservable one_pos zero_le_one (hε0 k) (d:=2*(i+1))
        (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (h (i+1))).val‖=
        ‖(grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨i+1+1,hmS⟩ x :
          gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1)))‖ := by
      rw [show (slotObservable one_pos zero_le_one (hε0 k) (d:=2*(i+1))
        (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (h (i+1))).val=_ from
          exc (i+1) hi]; rfl
    rw [e]; refine this.trans ?_
    have h1 : Real.exp (c*((⟨i+1+1,hmS⟩ : Fin (mStar (nS k)+2)):ℕ)) ≤ g k := by
      simp only [g]
      have : Real.exp (c*((i+1+1:ℕ):ℝ)) ≤ Real.exp (c*((mStar (nS k)+2:ℕ):ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : i+1+1 ≤ mStar (nS k)+2)) hc)
      have h3 : (1:ℝ) ≤ ((mStar (nS k)+3:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ mStar (nS k)+3)
      calc _ ≤ Real.exp (c*((mStar (nS k)+2:ℕ):ℝ)) := this
        _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le h3
    calc _ ≤ g k*L := mul_le_mul_of_nonneg_right h1 hL0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hg0
  -- the selected drift on every level
  have hσall : ∀ i ≤ mTest (nS k),∀ r ∈ Icc 0 (testB (nS k)),|3*(nS k:ℝ)*εS k*(((2*(i+1)+2).factorial:ℝ)*∑ t,h (i+1) t*
        ((Eg (i+1) ⟨selectedDrift (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
          (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹
          (symC _ (sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k)
            (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) i r))).val,
          fun p t => selected_drift_symmetric _ _ (symC _ (sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2)
            (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k))
            i r))).2 p t⟩).val t).re)| ≤ eσ k*(L+LP) := by
    intro i hi r hr
    have hmS : i+1 ≤ mStar (nS k) := by have := mTest_le (nS k); omega
    have hN := hON i hmS
    have hLL : 0 ≤ g k*(L+LP) := by positivity
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · refine (hs0k C hCs hC1 r hr Eg (hD (0+1) (by omega)) (hεr0 _) (hεr _) (hrgle _) x h hh exc hN hxN).trans ?_
      have := mul_le_mul_of_nonneg_right (le_abs_self (e0 k)) hLL
      have := mul_le_mul_of_nonneg_right (abs_nonneg (eS k)) hLL
      simp only [eσ]; nlinarith
    · refine (hsk C hCs hC1 i hipos hi r hr Eg (hD (i+1) (by omega)) (hεr0 _) (hεr _) (hrgle _) x h hh exc hN hxN).trans ?_
      have := mul_le_mul_of_nonneg_right (le_abs_self (eS k)) hLL
      have := mul_le_mul_of_nonneg_right (abs_nonneg (e0 k)) hLL
      simp only [eσ]; nlinarith
  -- the five items
  have I2 := hmk C hχ hCs hC1 rg Og Eg Qg hD hrg0 hrgle x h hh exc (σ:=eσ k*(L+LP))
    (fun i hi r hr => hσall i hi.le r hr)
  have I3 := htk C hχ hCs hC1 rg Og Eg Qg hD hrg0 hrgle x h hh exc (σ:=eσ k*(L+LP))
    (fun r hr => hσall _ le_rfl r hr)
  have I4 := hdk C hχ hCs hC1 rg Og Eg Qg hD hεr0 hεr x h hh exc
  have I5 := hrk C hχ hCs hC1 rg Og Eg Qg hD hrg0 hrgle x h hh exc
  -- the first item, integrated against its profile
  set q : ℝ := (nS k:ℝ)*εS k^2*(((2*0+2).factorial:ℝ)*∑ t,h 0 t*((Eg 0
          (symC (matSlot (dnLin one_pos zero_le_one (hε0 k) (hs k) C))
          (matSlot_symm (physical_fourth_return_symmetric one_pos zero_le_one (hε0 k) (hs k) C)))).val t).re) with hqd
  set prof : ℝ → ℝ := fun r => (1+(nS k:ℝ)*min r 1)^(-((1:ℝ)/6)) with hprofd
  have hprofC : ContinuousOn prof (uIcc 0 (testB (nS k))) := by
    rw [uIcc_of_le hB0]
    refine ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop)) fun r hr => Or.inl ?_
    have : 0 ≤ min r 1 := le_min hr.1 zero_le_one
    have : 0 ≤ (nS k:ℝ)*min r 1 := mul_nonneg (Nat.cast_nonneg _) this
    linarith
  have hprofI : IntervalIntegrable prof MeasureTheory.volume 0 (testB (nS k)) := hprofC.intervalIntegrable
  have hprof2 : IntervalIntegrable (fun r => ef2 k*prof r) MeasureTheory.volume 0 (testB (nS k)) :=
    hprofI.const_mul _
  have hRI : IntervalIntegrable (fun r => (|ef k|+ef2 k*prof r)*L) MeasureTheory.volume 0 (testB (nS k)) :=
    (IntervalIntegrable.add (intervalIntegrable_const (c:=|ef k|)) hprof2).mul_const _
  have hcL1 : Continuous fun r => |lvL (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k)
      (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg h 0-testChi (testB (nS k)) r*q| :=
    ((lvL_cont (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
      (testChi (testB (nS k))) C hχ (Pstar (nS k)) Eg h 0).sub (hχ.mul continuous_const)).abs
  have I1 : (∫ r in (0)..testB (nS k),|lvL (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k)
      (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg h 0-testChi (testB (nS k)) r*q|) ≤
      (((cutDegree (nS k):ℝ)+1)*|ef k|+|p2 k|)*L := by
    have hpt : ∀ r ∈ Icc 0 (testB (nS k)),|lvL (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k)
        (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg h 0-testChi (testB (nS k)) r*q| ≤
        (|ef k|+ef2 k*prof r)*L := fun r hr =>
      (hfk C hχ hC hC1 r hr rg Og Eg Qg hD hrg0 hrgle (hεr 0) x h (hh 0) (exc 0 (Nat.zero_le _))).trans
        (mul_le_mul_of_nonneg_right (by simp only [prof]; linarith [le_abs_self (ef k)]) hL0)
    refine (intervalIntegral.integral_mono_on hB0 (hcL1.intervalIntegrable _ _) hRI hpt).trans ?_
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_add intervalIntegrable_const hprof2,
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul,sub_zero]
    have hpi := profile_int_le hnk (one_le_testB (nS k))
    have hp1 : ef2 k*(∫ r in (0)..testB (nS k),prof r) ≤ |p2 k| :=
      (mul_le_mul_of_nonneg_left hpi (hef20 k)).trans (le_abs_self _)
    have hp2 : testB (nS k)*|ef k| ≤ ((cutDegree (nS k):ℝ)+1)*|ef k| :=
      mul_le_mul_of_nonneg_right hBk (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right (by linarith) hL0
  -- assemble
  refine (residual_int_le (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
    (testChi (testB (nS k))) C hχ (Pstar (nS k)) Eg Qg h (mTest (nS k)) hB0 q).trans ?_
  have hσ0 : 0 ≤ eσ k := by simp only [eσ]; positivity
  have b1 : testB (nS k)*(eσ k*(L+LP)) ≤ ((cutDegree (nS k):ℝ)+1)*eσ k*(L+LP) := by
    have := mul_le_mul_of_nonneg_right hBk (show 0 ≤ eσ k*(L+LP) by positivity); linarith
  have b2 := mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg (α:=ℝ) (mTest (nS k)))
  have c1 : em k*(L+LP) ≤ |em k| *(L+LP) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have c2 : et k*(L+LP) ≤ |et k| *(L+LP) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have c3 : e4 k*L ≤ |e4 k| *(L+LP) := (mul_le_mul_of_nonneg_right (le_abs_self _) hL0).trans
    (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  have c4 : er k*(L+LP) ≤ |er k| *(L+LP) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have c5 : (((cutDegree (nS k):ℝ)+1)*|ef k|+|p2 k|)*L ≤ (((cutDegree (nS k):ℝ)+1)*|ef k|+|p2 k|)*(L+LP) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have eq : (((cutDegree (nS k):ℝ)+1)*|ef k|+|p2 k|+|em k|+
      (mTest (nS k):ℝ)*(((cutDegree (nS k):ℝ)+1)*eσ k)+|et k|+((cutDegree (nS k):ℝ)+1)*eσ k+|e4 k|+|er k|)*(L+LP) =
      (((cutDegree (nS k):ℝ)+1)*|ef k|+|p2 k|)*(L+LP)+|em k| *(L+LP)+(mTest (nS k):ℝ)*(((cutDegree (nS k):ℝ)+1)*eσ k*(L+LP))+
      |et k| *(L+LP)+((cutDegree (nS k):ℝ)+1)*eσ k*(L+LP)+|e4 k| *(L+LP)+|er k| *(L+LP) := by ring
  show _ ≤ (((cutDegree (nS k):ℝ)+1)*|ef k|+|p2 k|+|em k|+
      (mTest (nS k):ℝ)*(((cutDegree (nS k):ℝ)+1)*eσ k)+|et k|+((cutDegree (nS k):ℝ)+1)*eσ k+|e4 k|+|er k|)*(L+LP)
  rw [eq]
  linarith

/-- **The read-back residual along the sequence** (`read_seq` with the first level of the selected drift from `sel0_seq`). -/
theorem read_seq_full (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ} (hℓ : 0<ℓ)
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps 1 C0 (nS k) (a k) (τ k) (z k)) {Cd : ℝ} (hCd : 0 ≤ Cd):
    ∃ c2 : ℝ,0<c2 ∧ ∀ c : ℝ,0<c → c<c2 → ∃ e : ℕ → ℝ,ExpSmall nS e ∧ ∀ᶠ k in atTop,
      ∀ C : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,
      ∀ (hχ : Continuous (testChi (testB (nS k)))),
      (∀ a b,C a b=C b a) → ‖(WithLp.toLp 2 (matSlot C) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 →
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
                MeasureTheory.Lp ℝ 2 (gibbs (nS k) (MS k) 1 1 (εS k)))),
      ∫ r in (0)..testB (nS k),|(∑ i ∈ range (mTest (nS k)+1),levelRd (ε:=εS k) Eg Qg
          (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹
          (fun i => (zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
            (testChi (testB (nS k))) C (Pstar (nS k)) i r).ofLp)
          (fun i => (yTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
            (testChi (testB (nS k))) C (Pstar (nS k)) i r).ofLp)
          (fun i => sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k)
            (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) i r))
          (fun i => sym_of_fixed (yTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k)
            (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) i r)) h i)-
        riseRd (ε:=εS k) Eg (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹
          (fun i => (zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
            (testChi (testB (nS k))) C (Pstar (nS k)) i r).ofLp) h (mTest (nS k))-
        testChi (testB (nS k)) r*((nS k:ℝ)*εS k^2*(((2*0+2).factorial:ℝ)*∑ t,h 0 t*((Eg 0
          (symC (matSlot (dnLin one_pos zero_le_one (hε0 k) (hs k) C))
          (matSlot_symm (physical_fourth_return_symmetric one_pos zero_le_one (hε0 k) (hs k) C)))).val t).re))| ≤
        e k*(‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖+
          ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c
            (projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
              (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x))‖) :=
  read_seq nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat hCd
    (sel0_seq nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat hCd)

end
end SlabHeat3D
