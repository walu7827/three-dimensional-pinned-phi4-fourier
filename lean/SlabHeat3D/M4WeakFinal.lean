import SlabHeat3D.M4ReadSeq
import SlabHeat3D.M4NormSeq
import SlabHeat3D.M4WeakAssemble
import SlabHeat3D.M4WeakTest2
import SlabHeat3D.M4WeakMono
import SlabHeat3D.M4TstarFun
import SlabHeat3D.M4DnSector
import SlabHeat3D.StableFinal

/-!
# M4: estimate (weak) along the sequence

`weakEstimate_of_pos`: for `ℓ>0`, `WeakEstimate ℓ`. On each slab of the sequence the test of
technical.tex is the trial polynomial `Z_{\rm pol}` of the read-back (`weakTest2_of_zPol`):
- its source is the coefficient `C` of `F=O_2C` (`dF_paper`), normalized by `‖C‖=1` and the positive
  multiple `λF` (`weakAt_of_test_mul`); `‖λF‖\ge1` (`F_norm_ge`);
- the weighted norms are those of `zpol_norm_seq` (paper (289)–(290)); the envelope is `B_*/4\le∫χ`
  (`testChi_int`);
- the read-back residual is `read_seq_full`;
- the diagonal grade estimates of the levels `j\le m+3` are `dge_family_seq`.
Then `δ=(a+e)/(B_*s+e)` is exponentially small and `C_0=(B_*s+e)/(B_*/4)\le4s+4`.
The hypotheses `3ε<1` and `ε\to0` of the sequence lemmas hold eventually; `ε` is changed on finitely
many indices, which does not change `WeakAt` there (`weakAt_eps_congr`).
-/

namespace SlabHeat3D
open Filter Topology Finset Set MeasureTheory FiniteMin Matrix Tensor EulerSum
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

section slab
variable {n M : ℕ} [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs

omit [NeZero M] in
theorem matSlot_smul (t : ℝ) (C : Matrix J J ℝ) : matSlot (t • C)=t • matSlot C := by
  funext p; simp [matSlot]

/-- `‖C‖\le‖O_2C‖` for symmetric `C` (homogeneous form of `F_norm_ge`). -/
theorem slot_norm_le_o2 {r0 : ℝ} {O : symmetricTensors J (2*0+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    (hD0 : DiagonalGradeEstimate (U) 1 1 ε r0 O E Q) (hεr : ε*r0 ≤ 1/2)
    {C : Matrix J J ℝ} (hC : ∀ a b,C a b=C b a) :
    ‖(WithLp.toLp 2 (matSlot C) : Ten J 2)‖ ≤ ‖o2Lin one_pos zero_le_one hε hs C‖ := by
  by_cases h0 : ‖(WithLp.toLp 2 (matSlot C) : Ten J 2)‖=0
  · rw [h0]; exact norm_nonneg _
  set t := ‖(WithLp.toLp 2 (matSlot C) : Ten J 2)‖ with htd
  have ht : 0<t := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have hC' : ∀ a b,(t⁻¹ • C) a b=(t⁻¹ • C) b a := fun a b => by simp [hC a b]
  have hn1 : ‖(WithLp.toLp 2 (matSlot (t⁻¹ • C)) : Ten J 2)‖=1 := by
    rw [matSlot_smul,WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 ht),← htd,
      inv_mul_cancel₀ ht.ne']
  have := F_norm_ge hε hs hD0 hεr hC' hn1
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 ht)] at this
  rwa [le_inv_mul_iff₀ ht,mul_one] at this

/-- `O_2` is injective on symmetric coefficients. -/
theorem o2_inj {r0 : ℝ} {O : symmetricTensors J (2*0+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    (hD0 : DiagonalGradeEstimate (U) 1 1 ε r0 O E Q) (hεr : ε*r0 ≤ 1/2)
    {C1 C2 : Matrix J J ℝ} (h1 : ∀ a b,C1 a b=C1 b a) (h2 : ∀ a b,C2 a b=C2 b a)
    (he : o2Lin one_pos zero_le_one hε hs C1=o2Lin one_pos zero_le_one hε hs C2) : C1=C2 := by
  have hd : ∀ a b,(C1-C2) a b=(C1-C2) b a := fun a b => by simp [h1 a b,h2 a b]
  have hle := slot_norm_le_o2 hε hs hD0 hεr hd
  rw [map_sub,he,sub_self,norm_zero] at hle
  have h0 : (WithLp.toLp 2 (matSlot (C1-C2)) : Ten J 2)=0 := norm_le_zero_iff.1 hle
  have h0' : matSlot (C1-C2)=0 := by
    have := congrArg (WithLp.ofLp) h0; simpa using this
  ext a b
  have := congrFun h0' ![a,b]
  simp only [matSlot,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Pi.zero_apply,
    Matrix.sub_apply] at this
  linarith

end slab

/-- `WeakAt` depends on `ε` only through its value. -/
theorem weakAt_eps_congr {n M : ℕ} [NeZero M] {e1 e2 : ℝ} (h : e1=e2) (h1 : 0 ≤ e1) (h2 : 0 ≤ e2)
    (s1 : 3*e1<(1:ℝ)^4) (s2 : 3*e2<(1:ℝ)^4) (m : ℕ) (c δ C : ℝ)
    (hw : WeakAt (n:=n) (M:=M) one_pos zero_le_one h1 s1 m c δ C) :
    WeakAt (n:=n) (M:=M) one_pos zero_le_one h2 s2 m c δ C := by
  subst h; exact hw

set_option maxHeartbeats 16000000 in
/-- **(weak) along a sequence with `3ε<1` and `ε→0`.** -/
theorem weak_seq (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ} (hℓ : 0<ℓ)
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ)) :
    ∃ bδ c C : ℝ,0<bδ ∧ 0<c ∧ ∀ᶠ k in atTop,
      WeakAt (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (hs k) (mStar (nS k)) c (cutError bδ (nS k)) C := by
  classical
  obtain ⟨C0,hC0,hco,ι,hι,a,τ,z,hdat⟩ := tstar_fun (nS:=nS) one_pos hn
  obtain ⟨Cd,hCd,hfam⟩ := dge_family_seq nS MS εS hn hε0 hs hnε
  obtain ⟨c2,hc2,hread⟩ := read_seq_full nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat hCd
  obtain ⟨c3,hc3,hnorm⟩ := zpol_norm_seq nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat hCd
  set c : ℝ := min c2 c3/2 with hcd
  have hcp : 0<c := by positivity
  have hcc2 : c<c2 := by have := min_le_left c2 c3; linarith
  have hcc3 : c ≤ c3 := by have := min_le_right c2 c3; linarith
  obtain ⟨e,he,hev⟩ := hread c hcp hcc2
  obtain ⟨sS,aS,hsS,haS,hnev⟩ := hnorm c hcp hcc3
  obtain ⟨bδ,hbδ,hsmall⟩ := (haS.mono (Eventually.of_forall fun k => (abs_abs (aS k)).le)).add hn
    (he.mono (Eventually.of_forall fun k => (abs_abs (e k)).le))
  refine ⟨bδ,c,4*(sS+1)+4,hbδ,hcp,?_⟩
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
  have hn0 : ∀ᶠ k in atTop,0<nS k := hn.eventually (eventually_gt_atTop 0)
  filter_upwards [hfam,hev,hnev,hsmall,e3,hn0] with k hfk hek hnk hsk hερ hnk0
  obtain ⟨rg,Og,Eg,Qg,hD,hrg0,hrgle⟩ := hfk
  have hεr : ∀ j,εS k*rg j ≤ 1/2 := fun j => le_trans (mul_le_mul_of_nonneg_left (hrgle j) (hε0 k)) hερ
  have hB1 : 1 ≤ testB (nS k) := one_le_testB _
  have hB0 : 0 ≤ testB (nS k) := zero_le_one.trans hB1
  have hcut1 : cutError bδ (nS k) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k)); nlinarith)
  have hsk' : |aS k|+|e k| ≤ cutError bδ (nS k) := (le_abs_self _).trans hsk
  have he1 : |e k| ≤ 1 := by linarith [abs_nonneg (aS k)]
  set s : ℝ := sS+1 with hsd
  have hs1 : 1 ≤ s := by linarith
  have hW := weakAt_of_test_mul (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (hs k) (mStar (nS k)) c
    (B:=testB (nS k)) (ι:=testB (nS k)/4) (a:=|aS k|) (s:=s) (e:=|e k|) hB0 (by positivity)
    (by positivity) (abs_nonneg _) (by positivity) (abs_nonneg _) ?_
  · refine WeakAt.mono one_pos zero_le_one (hε0 k) (hs k) hW (by positivity) ?_
      (div_nonneg (by nlinarith [abs_nonneg (e k)]) (by linarith)) ?_
    · have hden : 1 ≤ testB (nS k)*s+|e k| := by nlinarith [abs_nonneg (e k)]
      exact (div_le_self (by positivity) hden).trans hsk'
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
  -- the test for a positive multiple of each `F`
  intro F hF hF0
  obtain ⟨C1,hFC1,-⟩ := dF_paper (hε0 k) (hs k) (mStar (nS k)) (by have := mStar_ge (nS k); omega) F hF
  set t := ‖(WithLp.toLp 2 (matSlot C1.1) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖ with htd
  have hsym1 : ∀ a b,C1.1 a b=C1.1 b a := fun a b => by
    have := congrFun (congrFun C1.2.1 b) a; simpa [Matrix.transpose_apply] using this
  have ht : 0<t := by
    refine lt_of_le_of_ne (norm_nonneg _) (fun h0 => hF0 ?_)
    have h1 : (WithLp.toLp 2 (matSlot C1.1) : Ten (SlabCoord (Site (nS k) (MS k))) 2)=0 :=
      norm_eq_zero.1 h0.symm
    have h2 : matSlot C1.1=0 := by have := congrArg (WithLp.ofLp) h1; simpa using this
    have h3 : C1.1=0 := by
      ext a b
      have := congrFun h2 ![a,b]
      simpa [matSlot] using this
    apply Subtype.ext
    rw [hFC1,h3,map_zero]; rfl
  refine ⟨t⁻¹,inv_pos.2 ht,?_⟩
  have hFl : pi2V (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (hs k) (mStar (nS k)+1)
      (Nat.le_add_left 1 (mStar (nS k))) (t⁻¹ • F)=t⁻¹ • F := by rw [map_smul,hF]
  obtain ⟨C2,hFC2,hDF2⟩ := dF_paper (hε0 k) (hs k) (mStar (nS k)) (by have := mStar_ge (nS k); omega)
    (t⁻¹ • F) hFl
  have hsym2 : ∀ a b,C2.1 a b=C2.1 b a := fun a b => by
    have := congrFun (congrFun C2.2.1 b) a; simpa [Matrix.transpose_apply] using this
  have hD0 := hD 0 (by omega)
  have hC2 : C2.1=t⁻¹ • C1.1 := by
    refine o2_inj (hε0 k) (hs k) hD0 (hεr 0) hsym2 (fun a b => by simp [hsym1 a b]) ?_
    rw [map_smul,← hFC2,← hFC1]; rfl
  have hC2n : ‖(WithLp.toLp 2 (matSlot C2.1) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 := by
    rw [hC2,matSlot_smul,WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 ht),← htd,
      inv_mul_cancel₀ ht.ne']
  have hF1 : 1 ≤ ‖t⁻¹ • F‖ := by
    have := F_norm_ge (hε0 k) (hs k) hD0 (hεr 0) hsym2 hC2n
    rw [← hFC2] at this; exact this
  have hnb := hnk C2.1 hsym2 hC2n rg Og Eg Qg hD hrg0 hrgle
  refine weakTest2_of_zPol (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
    (testChi (testB (nS k))) C2.1 (testChi_cont _) hsym2 (Pstar (nS k)) hnk0 (mStar (nS k)) (mTest (nS k))
    (by have := mTest_le (nS k); omega) c rg Og Eg Qg hD (t⁻¹ • F) hDF2 ?_ ?_ ?_ ?_
  · exact (testChi_int (by linarith)).trans (le_abs_self _)
  · exact hnb.2.trans ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hF1))
  · intro r hr
    exact (hnb.1 r hr).trans ((by linarith : sS ≤ s).trans (le_mul_of_one_le_right (by linarith) hF1))
  · intro x h hh eh
    refine (hek C2.1 (testChi_cont _) hsym2 hC2n rg Og Eg Qg hD hrg0 hrgle x h hh eh).trans ?_
    have hLL := add_nonneg (norm_nonneg (lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x))
      (norm_nonneg (lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c
        (projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
          (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x))))
    have : e k ≤ |e k| *‖t⁻¹ • F‖ := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hF1)
    exact mul_le_mul_of_nonneg_right this hLL

/-- **Estimate (weak)** (`WeakEstimate ℓ`) for every `ℓ>0`. -/
theorem weakEstimate_of_pos {ℓ : ℝ} (hℓ : 0<ℓ) : WeakEstimate ℓ := by
  intro nS MS _ εS a b ha hn hab hε hnε
  classical
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := le_trans (by have := hε 0; positivity) (hnε1 0)
  have hεt : Tendsto εS atTop (𝓝 0) := (negl_eps hn hℓ10 hnε1).tendsto hn
  set εS' : ℕ → ℝ := fun k => if 3*εS k<(1:ℝ)^4 then εS k else 0 with hεd
  have hε0' : ∀ k,0 ≤ εS' k := fun k => by
    simp only [hεd]; split_ifs
    · exact hε k
    · exact le_rfl
  have hs' : ∀ k,3*εS' k<(1:ℝ)^4 := fun k => by
    simp only [hεd]; split_ifs with h
    · exact h
    · norm_num
  have hevq : ∀ᶠ k in atTop,εS' k=εS k := by
    filter_upwards [hεt.eventually (Iio_mem_nhds (show (0:ℝ)<1/3 by norm_num))] with k hk
    have hk' : εS k<1/3 := hk
    show (if 3*εS k<(1:ℝ)^4 then εS k else 0)=εS k
    rw [if_pos (by norm_num; linarith)]
  have hnε' : Tendsto (fun k => (nS k:ℝ)*εS' k^2) atTop (𝓝 ℓ) :=
    hnε.congr' (hevq.mono fun k hk => by simp only [hk])
  have hε' : Tendsto εS' atTop (𝓝 0) := hεt.congr' (hevq.mono fun k hk => hk.symm)
  obtain ⟨bδ,c,C,hbδ,hc,hW⟩ := weak_seq nS MS εS' hn ha (fun k => (hab k).1) hε0' hs' hε' hℓ hnε'
  refine ⟨bδ,c,C,hbδ,hc,?_⟩
  filter_upwards [hW,hevq] with k hk hq
  intro hsk
  exact weakAt_eps_congr hq (hε0' k) (hε k) (hs' k) hsk _ _ _ _ hk

/-- **Estimate 4.1 (p)** (M4's endpoint): from (stable) (`stable_estimate`) and (weak)
(`weakEstimate_of_pos`) by the finite minimization (`poisson_of_weak`), along every admissible
sequence there are temperate polynomial trials `p` with `‖p‖\le C` and `‖B-𝒦p‖\le Ce^{-bk}`. -/
theorem estimate_p {ℓ : ℝ} (hℓ : 0<ℓ)
    (nS MS : ℕ → ℕ) [∀ k, NeZero (MS k)] (εS : ℕ → ℝ) (a b : ℝ) (ha : 0<a)
    (hn : Tendsto nS atTop atTop)
    (hab : ∀ k, a*(nS k:ℝ) ≤ MS k ∧ (MS k:ℝ) ≤ b*nS k) (hε : ∀ k, 0 ≤ εS k)
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ)) :
    ∃ bδ C : ℝ,0<bδ ∧ ∃ p : ∀ k,Phase (nS k) (MS k) → ℝ,(∀ k,Function.HasTemperateGrowth (p k)) ∧
      ∀ᶠ k in atTop,gibbsNorm 1 1 (εS k) (p k) ≤ C ∧
        gibbsNorm 1 1 (εS k) (transitTrialResidual 1 1 (εS k) (p k)) ≤ C*cutError bδ (nS k) :=
  poisson_of_weak (stable_estimate hℓ) (weakEstimate_of_pos hℓ) nS MS εS a b ha hn hab hε hnε

end
end SlabHeat3D
