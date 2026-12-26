import SlabHeat3D.M4EnergyScales
import SlabHeat3D.M4DescNonneg
import SlabHeat3D.M4WeightsSeq
import SlabHeat3D.M4KernelG0

/-!
# M4: the descent bounds of the test are negligible along the sequence

`negl_desc_test`: `negl_descTest` at the scales of the test (`test_scale_facts`), for both descent
bounds used by `test_energy3` (the levels, `σ=2`, and the last insertion, `σ=1`). With
`descTestB_nonneg` this gives the two sums used there: over `l\le P` at a level `i<m`
(`negl_desc_sum`), and over `i'<i`, `l\le P` at a level `i\le m` (`negl_desc_sum2`).
-/

namespace SlabHeat3D
open Filter Topology Finset EulerSum Set
noncomputable section

variable {nS : ℕ → ℕ}

theorem coarse_mTest (hn : Tendsto nS atTop atTop) : Coarse nS (fun k => (mTest (nS k):ℝ)) :=
  ((Coarse.const hn 34).mul hn ((Coarse.const hn 1).add hn (coarse_k hn))).mono
    (Eventually.of_forall fun k => by
      rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (by positivity)]; exact mTest_lin _)

theorem coarse_Pstar1 (hn : Tendsto nS atTop atTop) : Coarse nS (fun k => (Pstar (nS k):ℝ)+1) := by
  refine coarse_of_le_exp hn (C:=2) (by norm_num) ?_
  filter_upwards [(cutDegree_seq hn).eventually (eventually_ge_atTop 1)] with k hK
  have hu := cutU_ge_one hK
  have hP := Pstar_le' (nS k)
  have h := poly_mono_29 hK hu
  have h8 : (cutDegree (nS k):ℝ)^8*cutU (nS k)^2 ≤ (cutDegree (nS k):ℝ)^9*cutU (nS k)^2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) (by positivity)
  rw [abs_of_nonneg (by positivity)]
  have : (Pstar (nS k):ℝ)+1 ≤ 2*(1+(cutDegree (nS k):ℝ)^11*cutU (nS k)^3) := by linarith [h.2.1]
  exact this.trans le_exp_self_tE

theorem mTest_pos (n : ℕ) : 0 < mTest n := by
  have := (hStar_spec n).1; unfold mTest; omega

theorem Ustar_le_nB {n : ℕ} {B : ℝ} (hB : 1 ≤ B) : Ustar n ≤ n*B := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; unfold Ustar; simp
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast h
    exact (Ustar_le_self h1).trans (le_mul_of_one_le_right (by linarith) hB)

set_option maxHeartbeats 4000000 in
/-- **The descent bounds of the test are negligible** (`negl_descTest` at the scales of the test). -/
theorem negl_desc_test (hn : Tendsto nS atTop atTop) {ν : ℝ} (p : 0<ν) {ℓ1 : ℝ} (hℓ : 0 ≤ ℓ1) (εS : ℕ → ℝ)
    (hε0 : ∀ j,0 ≤ εS j) (hnε : ∀ j,(nS j:ℝ)*εS j^2 ≤ ℓ1) {c Cg Dχ C0 : ℝ} (hc : 0 ≤ c) (hDχ : 0 ≤ Dχ)
    (hC0 : 0 ≤ C0) (HS : ℕ → ℝ) (hH0 : ∀ j,0 ≤ HS j) (hH : Coarse nS HS)
    (saS : ℕ → ℝ) (hsa0 : ∀ j,0 ≤ saS j) (hsa : ∀ᶠ j in atTop,saS j ≤ Real.exp (C0*((cutDegree (nS j):ℝ)*cutU (nS j))))
    {σ Cs μs Lk Cl κ μ : ℝ} (hσ : 0 ≤ σ) (hLk : 0 ≤ Lk) (hCl : 0 ≤ Cl) (hκ : 0 ≤ κ) (hμ : 0<μ)
    (mcS : ℕ → ℝ) (hmc0 : ∀ j,0 ≤ mcS j) (hmc : Coarse nS mcS)
    (aiS : ℕ → ℝ) (hai : ∀ j,0 ≤ aiS j ∧ aiS j ≤ 1/ν)
    (δS KδS : ℕ → ℝ) (hKδ : Coarse nS KδS) (hδ0 : ∀ j,0 ≤ δS j) (hδ : ∀ j,δS j ≤ KδS j/nS j) :
    Negl nS (fun j => ((range (mTest (nS j))) ×ˢ (range (Pstar (nS j)+1))).sup'
      ⟨(0,0),by simp [mTest_pos (nS j)]⟩
      (fun il => descTestB ν (nS j) il.1 il.2 (εS j) ((nS j:ℝ)*εS j^2) (testB (nS j)) (testCL c (HS j) (nS j))
        (testp Cg (nS j)) 1 (Dχ/testB (nS j)) (|(nS j:ℝ)*εS j| * raiseCost ν 1) 1 (saS j) σ Cs μs
        ((nS j:ℝ)^((1:ℝ)/20)) Cl κ μ Lk (mcS j) (1/ν) (aiS j) (δS j) (testKr0 ν ℓ1 (testCL c (HS j) (nS j)) (nS j))
        (scTest (nS j)))) := by
  obtain ⟨C1,hC1,hCL1,hCLc,hp,hBc,hX1,hX2,hXc,hKr,hq,-⟩ :=
    test_scale_facts hn hℓ εS hε0 hnε (Cg:=Cg) hc hDχ HS hH0 hH
  have eK : ∀ᶠ j in atTop,(1:ℝ) ≤ cutDegree (nS j) := (cutDegree_seq hn).eventually (eventually_ge_atTop 1)
  have eN : ∀ᶠ j in atTop,1 ≤ nS j := hn.eventually (eventually_ge_atTop 1)
  have hB0 : ∀ j,0 ≤ testB (nS j) := fun j => by linarith [one_le_testB (nS j)]
  have hCLp : ∀ j,0 < testCL c (HS j) (nS j) := fun j => lt_of_lt_of_le zero_lt_one (hCL1 j)
  have hQ : ∀ j,0 ≤ riseQ ν (testCL c (HS j) (nS j)) := fun j => by
    unfold riseQ; have := (mixed_cost_pos (ν:=ν) (hCLp j)).le; have := physRowConst_nonneg ν; positivity
  set C2 : ℝ := ℓ1+146+C0 with hC2d
  refine negl_descTest hn ν (A:=1) (σ:=σ) (Cs:=Cs) (μs:=μs) (C1:=max C1 C2) (C2:=34) (C3:=C0) hσ hLk
    (by positivity) hCl hκ hμ (le_max_of_le_left hC1) (by norm_num) hC0 hℓ (fun j => mTest (nS j))
    (fun j => Pstar (nS j)) (fun j => mTest_pos (nS j))
    (Eventually.of_forall fun j => by
      have := mTest_le (nS j); have : ((mTest (nS j)+4:ℕ):ℝ) ≤ mStar (nS j) := by exact_mod_cast this
      push_cast at this; linarith)
    (Eventually.of_forall fun j => mTest_lin _) (fun j => le_rfl) εS (fun j => testB (nS j))
    (fun j => testCL c (HS j) (nS j)) (fun j => testp Cg (nS j)) (fun _ => 1) (fun j => Dχ/testB (nS j))
    (fun j => |(nS j:ℝ)*εS j| * raiseCost ν 1) (fun _ => 1) saS mcS aiS δS KδS
    (fun j => testKr0 ν ℓ1 (testCL c (HS j) (nS j)) (nS j))
    (fun j => ((2*mTest (nS j)+4:ℕ):ℝ)*Real.exp (3*((cutDegree (nS j):ℝ)^8+1))) (fun j => scTest (nS j))
    hε0 hnε hB0 hBc ?_ (fun j => Ustar_le_nB (one_le_testB _)) hCLp hCLc (fun j => (Real.exp_pos _).le) hp
    (fun _ => zero_le_one) (fun j => div_nonneg hDχ (hB0 j))
    (fun j => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (fun _ => zero_le_one) hX1 hX2 hXc
    ((Coarse.const hn 1).mono (Eventually.of_forall fun j => by simp)) hsa0 hsa hmc0 hmc hai hKδ hδ0 hδ
    (fun j => by unfold testKr0; have := hB0 j; have := hQ j; positivity)
    (hKr.mono fun j h => h.trans (exp_mul_mono (le_max_left _ _) (by
      have := cutU_nonneg (nS j); positivity)))
    ?_ (hq.mono fun j h => h.trans (exp_mul_mono (le_max_left _ _) (by
      have := cutU_nonneg (nS j); positivity)))
    (fun j i hi => scTest_le (nS j) hi) (coarse_scTest hn) ?_ ?_
  · -- `e^{nε^2B}` is coarse
    refine (coarse_expB hn (c:=ℓ1) hℓ (fun j => testB (nS j)) (fun j => testB_le _)).mono
      (Eventually.of_forall fun j => ?_)
    rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have := hB0 j
    nlinarith [hnε j]
  · -- the rises
    filter_upwards [eN] with j hN i hi
    exact (riseK_le (by omega) (hQ j) (hB0 j) (hnε j) i).trans
      (mul_le_mul_of_nonneg_right (by have : (i:ℝ) ≤ mTest (nS j) := by exact_mod_cast hi
                                      linarith) (Real.sqrt_nonneg _))
  · -- the first generator bound
    filter_upwards [hKr,eN] with j hj hN i hi
    have hn0 : (0:ℝ) < nS j := by have : (1:ℝ) ≤ nS j := by exact_mod_cast hN
                                  linarith
    have hX : 0 ≤ 2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν (testCL c (HS j) (nS j))) := by
      have := (mixed_cost_pos (ν:=ν) (hCLp j)).le; have := physRowConst_nonneg ν; positivity
    have hXQ : 2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν (testCL c (HS j) (nS j))) ≤
        riseQ ν (testCL c (HS j) (nS j)) := by unfold riseQ; linarith
    have e1 : εS j*Real.sqrt (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν (testCL c (HS j) (nS j)))*
        (nS j*testB (nS j))) ≤ Real.sqrt (ℓ1*riseQ ν (testCL c (HS j) (nS j))*testB (nS j)) := by
      rw [← Real.sqrt_sq (hε0 j),← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have hb := hB0 j
      have h1 : εS j^2*(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν (testCL c (HS j) (nS j)))*
          (nS j*testB (nS j))) = ((nS j:ℝ)*εS j^2)*(2*(physRowConst ν*physRowConst ν)*
          (13*EulerSum.mixedCost44 ν (testCL c (HS j) (nS j))))*testB (nS j) := by ring
      rw [h1]
      have := mul_le_mul (hnε j) hXQ hX hℓ
      exact mul_le_mul_of_nonneg_right this hb
    have hi' : (((2*i+3:ℕ):ℝ)+1) ≤ 2*(mTest (nS j):ℝ)+4 := by
      have : (i:ℝ)+1 ≤ mTest (nS j) := by exact_mod_cast hi
      push_cast; linarith
    calc εS j*((((2*i+3:ℕ):ℝ)+1)*Real.sqrt (2*(physRowConst ν*physRowConst ν)*
          (13*EulerSum.mixedCost44 ν (testCL c (HS j) (nS j)))*(nS j*testB (nS j))))
        = (((2*i+3:ℕ):ℝ)+1)*(εS j*Real.sqrt (2*(physRowConst ν*physRowConst ν)*
          (13*EulerSum.mixedCost44 ν (testCL c (HS j) (nS j)))*(nS j*testB (nS j)))) := by ring
      _ ≤ (2*(mTest (nS j):ℝ)+4)*Real.sqrt (ℓ1*riseQ ν (testCL c (HS j) (nS j))*testB (nS j)) :=
          mul_le_mul hi' e1 (mul_nonneg (hε0 j) (Real.sqrt_nonneg _)) (by positivity)
      _ ≤ _ := hj.trans (exp_mul_mono (le_max_left _ _) (by have := cutU_nonneg (nS j); positivity))
  · -- the second generator bound
    filter_upwards [hsa,eK] with j hj hK i hi
    have hu := cutU_ge_one hK
    have hP := poly_mono_29 hK hu
    set K := (cutDegree (nS j):ℝ)
    set u := cutU (nS j)
    have hK0 : 0 ≤ K := by linarith
    have hKu : K*u ≤ 1+K^2*u := by nlinarith
    have hk1 : K ≤ 1+K^2*u := by linarith [hP.2.2]
    have hb : |(nS j:ℝ)*εS j^2| ≤ ℓ1 := by rw [abs_of_nonneg (by have := hε0 j; positivity)]; exact hnε j
    have hB : testB (nS j) ≤ 1+K := by have := testB_le (nS j); linarith
    have hm : ((2*i+4:ℕ):ℝ) ≤ 72*(1+K) := by
      have : (i:ℝ) ≤ mTest (nS j) := by exact_mod_cast hi
      have := mTest_lin (nS j); push_cast; linarith
    have e1 : |(nS j:ℝ)*εS j^2| * (testB (nS j)*(((2*i+4:ℕ):ℝ)*saS j)) ≤
        ℓ1*((1+K)*((72*(1+K))*Real.exp (C0*(K*u)))) :=
      mul_le_mul hb (mul_le_mul hB (mul_le_mul hm hj (hsa0 j) (by positivity)) (by have := hsa0 j; positivity)
        (by positivity)) (by have := hB0 j; have := hsa0 j; positivity) hℓ
    have f1 : ℓ1 ≤ Real.exp ℓ1 := le_exp_self_tE
    have f2 : 1+K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
    have f3 : 72*(1+K) ≤ Real.exp (72*(1+K)) := le_exp_self_tE
    have e2 : ℓ1*((1+K)*((72*(1+K))*Real.exp (C0*(K*u)))) ≤
        Real.exp ℓ1*(Real.exp K*(Real.exp (72*(1+K))*Real.exp (C0*(K*u)))) :=
      mul_le_mul f1 (mul_le_mul f2 (mul_le_mul f3 le_rfl (Real.exp_pos _).le (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add] at e2
    refine e1.trans (e2.trans (Real.exp_le_exp.2 ?_))
    have hq0 : 0 ≤ K^2*u := by positivity
    have h2 : ℓ1+(K+(72*(1+K)+C0*(K*u))) ≤ C2*(1+K^2*u) := by
      simp only [C2]; nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

set_option maxHeartbeats 4000000 in
/-- **The two descent sums of `test_energy3` are negligible.** -/
theorem negl_desc_sums (hn : Tendsto nS atTop atTop) {ν : ℝ} (p : 0<ν) {ℓ1 : ℝ} (hℓ : 0 ≤ ℓ1) (εS : ℕ → ℝ)
    (hε0 : ∀ j,0 ≤ εS j) (hnε : ∀ j,(nS j:ℝ)*εS j^2 ≤ ℓ1) {c Cg Dχ C0 : ℝ} (hc : 0 ≤ c) (hDχ : 0 ≤ Dχ)
    (hC0 : 0 ≤ C0) (HS : ℕ → ℝ) (hH0 : ∀ j,0 ≤ HS j) (hH : Coarse nS HS)
    (saS : ℕ → ℝ) (hsa0 : ∀ j,0 ≤ saS j) (hsa : ∀ᶠ j in atTop,saS j ≤ Real.exp (C0*((cutDegree (nS j):ℝ)*cutU (nS j))))
    {σ Cs μs Lk Cl κ μ : ℝ} (hσ : 0 ≤ σ) (hLk : 0 ≤ Lk) (hCl : 0 ≤ Cl) (hκ : 0 ≤ κ) (hμ : 0<μ)
    (mcS : ℕ → ℝ) (hmc0 : ∀ j,0 ≤ mcS j) (hmc : Coarse nS mcS)
    (aiS : ℕ → ℝ) (hai : ∀ j,0 ≤ aiS j ∧ aiS j ≤ 1/ν)
    (δS KδS : ℕ → ℝ) (hKδ : Coarse nS KδS) (hδ0 : ∀ j,0 ≤ δS j) (hδ : ∀ j,δS j ≤ KδS j/nS j)
    (hCs : 0 ≤ Cs) (hμs : 0<μs) :
    (∀ iS : ℕ → ℕ,(∀ j,iS j < mTest (nS j)) → Negl nS (fun j => ∑ l ∈ range (Pstar (nS j)+1),
      descTestB ν (nS j) (iS j) l (εS j) ((nS j:ℝ)*εS j^2) (testB (nS j)) (testCL c (HS j) (nS j))
        (testp Cg (nS j)) 1 (Dχ/testB (nS j)) (|(nS j:ℝ)*εS j| * raiseCost ν 1) 1 (saS j) σ Cs μs
        ((nS j:ℝ)^((1:ℝ)/20)) Cl κ μ Lk (mcS j) (1/ν) (aiS j) (δS j) (testKr0 ν ℓ1 (testCL c (HS j) (nS j)) (nS j))
        (scTest (nS j)))) ∧
    (∀ iS : ℕ → ℕ,(∀ j,iS j ≤ mTest (nS j)) → Negl nS (fun j => ∑ i' ∈ range (iS j),∑ l ∈ range (Pstar (nS j)+1),
      descTestB ν (nS j) i' l (εS j) ((nS j:ℝ)*εS j^2) (testB (nS j)) (testCL c (HS j) (nS j))
        (testp Cg (nS j)) 1 (Dχ/testB (nS j)) (|(nS j:ℝ)*εS j| * raiseCost ν 1) 1 (saS j) σ Cs μs
        ((nS j:ℝ)^((1:ℝ)/20)) Cl κ μ Lk (mcS j) (1/ν) (aiS j) (δS j) (testKr0 ν ℓ1 (testCL c (HS j) (nS j)) (nS j))
        (scTest (nS j)))) := by
  have h := negl_desc_test hn p hℓ εS hε0 hnε (Cg:=Cg) hc hDχ hC0 HS hH0 hH saS hsa0 hsa (Cs:=Cs) (μs:=μs) hσ hLk hCl
    hκ hμ mcS hmc0 hmc aiS hai δS KδS hKδ hδ0 hδ
  have hP := coarse_Pstar1 (nS:=nS) hn
  have hCLp : ∀ j,0 < testCL c (HS j) (nS j) := fun j => Real.exp_pos _
  have hB0 : ∀ j,0 ≤ testB (nS j) := fun j => by linarith [one_le_testB (nS j)]
  have hnn : ∀ j i l,0 ≤ descTestB ν (nS j) i l (εS j) ((nS j:ℝ)*εS j^2) (testB (nS j)) (testCL c (HS j) (nS j))
        (testp Cg (nS j)) 1 (Dχ/testB (nS j)) (|(nS j:ℝ)*εS j| * raiseCost ν 1) 1 (saS j) σ Cs μs
        ((nS j:ℝ)^((1:ℝ)/20)) Cl κ μ Lk (mcS j) (1/ν) (aiS j) (δS j) (testKr0 ν ℓ1 (testCL c (HS j) (nS j)) (nS j))
        (scTest (nS j)) := fun j i l =>
    descTestB_nonneg ν (nS j) i l (hε0 j) (by have := hε0 j; positivity) (hB0 j) (hCLp j) (Real.exp_pos _).le
      zero_le_one (div_nonneg hDχ (hB0 j)) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) zero_le_one (hsa0 j)
      hσ hCs hμs (by positivity) hCl hμ hLk (hmc0 j) (hai j).1 (hδ0 j)
      (by unfold testKr0; have := hB0 j
          have : 0 ≤ riseQ ν (testCL c (HS j) (nS j)) := by
            unfold riseQ; have := (mixed_cost_pos (ν:=ν) (hCLp j)).le; have := physRowConst_nonneg ν; positivity
          positivity)
      (scTest_nonneg _) (Ustar_le_nB (one_le_testB _))
  obtain ⟨sup,hle,h⟩ : ∃ sup : ℕ → ℝ,(∀ j,∀ i < mTest (nS j),∀ l ≤ Pstar (nS j),
      descTestB ν (nS j) i l (εS j) ((nS j:ℝ)*εS j^2) (testB (nS j)) (testCL c (HS j) (nS j))
        (testp Cg (nS j)) 1 (Dχ/testB (nS j)) (|(nS j:ℝ)*εS j| * raiseCost ν 1) 1 (saS j) σ Cs μs
        ((nS j:ℝ)^((1:ℝ)/20)) Cl κ μ Lk (mcS j) (1/ν) (aiS j) (δS j) (testKr0 ν ℓ1 (testCL c (HS j) (nS j)) (nS j))
        (scTest (nS j)) ≤ sup j) ∧ Negl nS sup :=
    ⟨fun j => ((range (mTest (nS j))) ×ˢ (range (Pstar (nS j)+1))).sup'
      ⟨(0,0),by simp [mTest_pos (nS j)]⟩
      (fun il => descTestB ν (nS j) il.1 il.2 (εS j) ((nS j:ℝ)*εS j^2) (testB (nS j)) (testCL c (HS j) (nS j))
        (testp Cg (nS j)) 1 (Dχ/testB (nS j)) (|(nS j:ℝ)*εS j| * raiseCost ν 1) 1 (saS j) σ Cs μs
        ((nS j:ℝ)^((1:ℝ)/20)) Cl κ μ Lk (mcS j) (1/ν) (aiS j) (δS j) (testKr0 ν ℓ1 (testCL c (HS j) (nS j)) (nS j))
        (scTest (nS j))),fun j i hi l hl => by
      apply Finset.le_sup'_of_le _ (b:=(i,l)) (mem_product.2 ⟨mem_range.2 hi,mem_range.2 (Nat.lt_succ_of_le hl)⟩)
      exact le_rfl,h⟩
  have hs0 : ∀ j,0 ≤ sup j := fun j => (hnn j 0 0).trans (hle j 0 (mTest_pos _) 0 (Nat.zero_le _))
  have hl1 : ∀ j,∀ i < mTest (nS j),∑ l ∈ range (Pstar (nS j)+1),
      descTestB ν (nS j) i l (εS j) ((nS j:ℝ)*εS j^2) (testB (nS j)) (testCL c (HS j) (nS j))
        (testp Cg (nS j)) 1 (Dχ/testB (nS j)) (|(nS j:ℝ)*εS j| * raiseCost ν 1) 1 (saS j) σ Cs μs
        ((nS j:ℝ)^((1:ℝ)/20)) Cl κ μ Lk (mcS j) (1/ν) (aiS j) (δS j) (testKr0 ν ℓ1 (testCL c (HS j) (nS j)) (nS j))
        (scTest (nS j)) ≤ sup j*((Pstar (nS j):ℝ)+1) := by
    intro j i hi
    calc _ ≤ ∑ l ∈ range (Pstar (nS j)+1),sup j :=
          sum_le_sum fun l hl => hle j i hi l (Nat.lt_succ_iff.1 (mem_range.1 hl))
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring
  constructor
  · intro iS hiS
    refine (h.mul_coarse hn hP).mono (Eventually.of_forall fun j => ?_)
    rw [abs_of_nonneg (sum_nonneg fun l _ => hnn j _ l)]
    exact (hl1 j (iS j) (hiS j)).trans (le_abs_self _)
  · intro iS hiS
    refine ((h.mul_coarse hn hP).mul_coarse hn (coarse_mTest hn)).mono (Eventually.of_forall fun j => ?_)
    rw [abs_of_nonneg (sum_nonneg fun i' _ => sum_nonneg fun l _ => hnn j i' l)]
    refine le_trans ?_ (le_abs_self _)
    calc _ ≤ ∑ i' ∈ range (iS j),sup j*((Pstar (nS j):ℝ)+1) :=
          sum_le_sum fun i' hi' => hl1 j i' ((mem_range.1 hi').trans_le (hiS j))
      _ = (iS j:ℝ)*(sup j*((Pstar (nS j):ℝ)+1)) := by rw [sum_const,card_range,nsmul_eq_mul]
      _ ≤ (mTest (nS j):ℝ)*(sup j*((Pstar (nS j):ℝ)+1)) := by
        have : (iS j:ℝ) ≤ mTest (nS j) := by exact_mod_cast hiS j
        exact mul_le_mul_of_nonneg_right this (mul_nonneg (hs0 j) (by positivity))
      _ = _ := by ring

end
end SlabHeat3D
