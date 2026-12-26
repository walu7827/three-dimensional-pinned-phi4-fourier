import SlabHeat3D.M4TestScales
import SlabHeat3D.M4TestParams
import SlabHeat3D.M4SlabSizes
import SlabHeat3D.M4SeedCoarse
import SlabHeat3D.M4DescNegl
import SlabHeat3D.M4RiseAdj
import SlabHeat3D.M4DiagNegl
import SlabHeat3D.M4DescTestNegl
import SlabHeat3D.M4CoarseInst

/-!
# M4: the scales of the test along the sequence

The window `B_*=\max(1,k)`, the exponent of the insertion bound, the decay window `T_L/n`, and the
one coarse size `Y` of all generator bounds of the test recursion (`recF_test`, from `recF_unif`).
-/

namespace SlabHeat3D
open Filter Topology Finset EulerSum Set Matrix Tensor FiniteMin
noncomputable section

/-- The window `B_*=\max(1,k)` of the test. -/
def testB (n : ℕ) : ℝ := max 1 (cutDegree n:ℝ)

theorem one_le_testB (n : ℕ) : 1 ≤ testB n := le_max_left _ _

theorem scTest_nonneg (n i : ℕ) : 0 ≤ scTest n i := by
  unfold scTest penS penJ; split_ifs <;> positivity

theorem testB_le (n : ℕ) : testB n ≤ (cutDegree n:ℝ)+1 := by
  unfold testB; have := Nat.cast_nonneg (α:=ℝ) (cutDegree n); exact max_le (by linarith) (by linarith)

theorem le_exp_self_tE {x : ℝ} : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

/-- The exponent of the insertion bound: `(2m+5)\log(2+T_*)\le 438(1+k^2u)`. -/
theorem pk_exponent {n : ℕ} (hK : 1 ≤ (cutDegree n:ℝ)) {Cg : ℝ} (hCg : 0 ≤ Cg) :
    Cg*((2*mTest n+5:ℕ):ℝ)*Real.log (2+Tst n) ≤ 438*Cg*(1+(cutDegree n:ℝ)^2*cutU n) := by
  have hu := cutU_ge_one hK
  have hm := mTest_lin n
  have hl := log_two_add_Tst n
  have hl0 : 0 ≤ Real.log (2+Tst n) := Real.log_nonneg (by have := Real.exp_pos ((cutDegree n:ℝ)*cutU n); unfold Tst; linarith)
  have h1 : ((2*mTest n+5:ℕ):ℝ) ≤ 73*(1+(cutDegree n:ℝ)) := by push_cast; linarith
  have h2 := lin_log_poly hK hu
  have h3 : ((2*mTest n+5:ℕ):ℝ)*Real.log (2+Tst n) ≤ 73*((1+(cutDegree n:ℝ))*(2+(cutDegree n:ℝ)*cutU n)) := by
    calc _ ≤ 73*(1+(cutDegree n:ℝ))*(2+(cutDegree n:ℝ)*cutU n) :=
          mul_le_mul h1 hl hl0 (by positivity)
      _ = _ := by ring
  calc Cg*((2*mTest n+5:ℕ):ℝ)*Real.log (2+Tst n) = Cg*(((2*mTest n+5:ℕ):ℝ)*Real.log (2+Tst n)) := by ring
    _ ≤ Cg*(73*(6*(1+(cutDegree n:ℝ)^2*cutU n))) :=
        mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))) hCg
    _ = _ := by ring

/-- The decay window of the test: `T_L/n\le 225(1+k^9u^2)` once `H\le n/2`. -/
theorem window_div {n : ℕ} (hn : 0<n) (hK : 1 ≤ (cutDegree n:ℝ)) {H : ℝ} (hH : H ≤ (n:ℝ)/2) :
    ((mTest n:ℝ)+2*Pstar n+3)*(n*testB n+2*H)/n ≤ 225*(1+(cutDegree n:ℝ)^9*cutU n^2) := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hu := cutU_ge_one hK
  have hw := window_poly hK hu (mTest_lin n) (Pstar_le' n)
  have hB := testB_le n
  have h0 : (0:ℝ) ≤ (mTest n:ℝ)+2*Pstar n+3 := by positivity
  have h1 : (n*testB n+2*H)/n ≤ (cutDegree n:ℝ)+2 := by
    rw [div_le_iff₀ hnr]; nlinarith
  calc ((mTest n:ℝ)+2*Pstar n+3)*(n*testB n+2*H)/n = ((mTest n:ℝ)+2*Pstar n+3)*((n*testB n+2*H)/n) := by ring
    _ ≤ ((mTest n:ℝ)+2*Pstar n+3)*((cutDegree n:ℝ)+2) := mul_le_mul_of_nonneg_left h1 h0
    _ ≤ _ := hw

theorem poly_mono_29 {K u : ℝ} (hK : 1 ≤ K) (hu : 1 ≤ u) :
    1+K^2*u ≤ 1+K^9*u^2 ∧ 1+K^9*u^2 ≤ 1+K^11*u^3 ∧ 1+K ≤ 1+K^2*u := by
  have hK0 : 0 ≤ K := by linarith
  have a1 : K^2 ≤ K^9 := pow_le_pow_right₀ hK (by norm_num)
  have a2 : K^9 ≤ K^11 := pow_le_pow_right₀ hK (by norm_num)
  have b1 : u ≤ u^2 := by nlinarith
  have b2 : u^2 ≤ u^3 := by nlinarith
  have c1 : K ≤ K^2 := by nlinarith
  refine ⟨?_,?_,?_⟩
  · have : K^2*u ≤ K^9*u^2 := mul_le_mul a1 b1 (by linarith) (by positivity)
    linarith
  · have : K^9*u^2 ≤ K^11*u^3 := mul_le_mul a2 b2 (by positivity) (by positivity)
    linarith
  · have : K^2 ≤ K^2*u := le_mul_of_one_le_right (by positivity) hu
    linarith

theorem exp_mul_mono {a b x : ℝ} (hab : a ≤ b) (hx : 0 ≤ x) : Real.exp (a*x) ≤ Real.exp (b*x) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab hx)

/-- `riseQ` is linear in the decay constant above `1`. -/
theorem riseQ_le_lin {ν C : ℝ} (hC : 1 ≤ C) : riseQ ν C ≤ riseQ ν 1*C := by
  unfold riseQ
  have h := mixedCost_le_max (ν:=ν) (C:=C)
  rw [max_eq_right hC] at h
  have hp := physRowConst_nonneg ν
  have hp2 : 0 ≤ physRowConst ν*physRowConst ν := mul_nonneg hp hp
  calc 4*(2*(physRowConst ν*physRowConst ν)*(13*mixedCost44 ν C))
      ≤ 4*(2*(physRowConst ν*physRowConst ν)*(13*(mixedCost44 ν 1*C))) := by gcongr
    _ = _ := by ring

theorem sqrt_le_one_add {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ 1+x := by
  have h : x ≤ (1+x)^2 := by nlinarith
  calc Real.sqrt x ≤ Real.sqrt ((1+x)^2) := Real.sqrt_le_sqrt h
    _ = 1+x := Real.sqrt_sq (by linarith)

variable {nS : ℕ → ℕ}

/-- The decay constant `e^{c(1+T_L/n)}` of the test. -/
def testCL (c H : ℝ) (n : ℕ) : ℝ := Real.exp (c*(1+((mTest n:ℝ)+2*Pstar n+3)*(n*testB n+2*H)/n))

/-- The insertion bound `e^{C_g(2m+5)\log(2+T_*)}` of the test. -/
def testp (Cg : ℝ) (n : ℕ) : ℝ := Real.exp (max Cg 0*((2*mTest n+5:ℕ):ℝ)*Real.log (2+Tst n))

/-- The rise bound `(2m+4)\sqrt{\ell_1Q(C)B}` of the test. -/
def testKr0 (ν ℓ1 C : ℝ) (n : ℕ) : ℝ := (2*(mTest n:ℝ)+4)*Real.sqrt (ℓ1*riseQ ν C*testB n)

/-- **The scales of the test along the sequence**: the decay constant, the insertion bound, the
window and the seeds are coarse; the rise bound is `e^{C(1+k^9u^2)}`, the insertion rate `e^{C(1+k^2u)}`. -/
theorem test_scale_facts (hn : Tendsto nS atTop atTop) {ν : ℝ} {ℓ1 : ℝ} (hℓ : 0 ≤ ℓ1) (εS : ℕ → ℝ)
    (hε0 : ∀ j,0 ≤ εS j) (hnε : ∀ j,(nS j:ℝ)*εS j^2 ≤ ℓ1) {c Cg Dχ : ℝ} (hc : 0 ≤ c) (hDχ : 0 ≤ Dχ)
    (HS : ℕ → ℝ) (hH0 : ∀ j,0 ≤ HS j) (hH : Coarse nS HS) :
    ∃ C1 : ℝ,0 ≤ C1 ∧ (∀ j,1 ≤ testCL c (HS j) (nS j)) ∧ Coarse nS (fun j => testCL c (HS j) (nS j)) ∧
      Coarse nS (fun j => testp Cg (nS j)) ∧ Coarse nS (fun j => testB (nS j)) ∧
      Coarse nS (fun j => x00 (nS j) ν (εS j) (testCL c (HS j) (nS j)) (testB (nS j)) 1 1) ∧
      Coarse nS (fun j => x00 (nS j) ν (εS j) (testCL c (HS j) (nS j)) (testB (nS j)) (Dχ/testB (nS j)) 1) ∧
      Coarse nS (fun j => 1*(|(nS j:ℝ)*εS j| * raiseCost ν 1)/Real.sqrt (nS j)) ∧
      (∀ᶠ j in atTop,testKr0 ν ℓ1 (testCL c (HS j) (nS j)) (nS j) ≤
        Real.exp (C1*(1+(cutDegree (nS j):ℝ)^9*cutU (nS j)^2))) ∧
      (∀ᶠ j in atTop,(nS j:ℝ)*εS j^2*testp Cg (nS j)*testB (nS j) ≤
        Real.exp (C1*(1+(cutDegree (nS j):ℝ)^2*cutU (nS j)))) ∧
      (∀ᶠ j in atTop,HS j ≤ (nS j:ℝ)/2) := by
  set K : ℕ → ℝ := fun j => (cutDegree (nS j):ℝ) with hKd
  set u : ℕ → ℝ := fun j => cutU (nS j) with hud
  set CL : ℕ → ℝ := fun j => testCL c (HS j) (nS j) with hCLd
  set pk : ℕ → ℝ := fun j => testp Cg (nS j) with hpkd
  set A : ℝ := ℓ1*riseQ ν 1 with hAd
  have hQ1 : 0 ≤ riseQ ν 1 := by
    unfold riseQ; have := (mixed_cost_pos (ν:=ν) zero_lt_one).le; have := physRowConst_nonneg ν; positivity
  have hA : 0 ≤ A := mul_nonneg hℓ hQ1
  have hCg : 0 ≤ max Cg 0 := le_max_right _ _
  set C1 : ℝ := 72*(1+A)+2+226*c+ℓ1+438*max Cg 0+1 with hC1d
  have hC1 : 0 ≤ C1 := by positivity
  -- eventual facts
  have eK : ∀ᶠ j in atTop,(1:ℝ) ≤ K j := (cutDegree_seq hn).eventually (eventually_ge_atTop 1)
  have eN : ∀ᶠ j in atTop,4 ≤ nS j := hn.eventually (eventually_ge_atTop 4)
  have eH : ∀ᶠ j in atTop,HS j ≤ (nS j:ℝ)/2 := by
    filter_upwards [hH (1/2) (by norm_num),eN] with j hj hj4
    have h4 : (4:ℝ) ≤ nS j := by exact_mod_cast hj4
    have hs : (nS j:ℝ)^((1:ℝ)/2) = Real.sqrt (nS j) := (Real.sqrt_eq_rpow _).symm
    rw [hs] at hj
    have hsq := Real.sq_sqrt (show (0:ℝ) ≤ nS j by linarith)
    have h2 : 2 ≤ Real.sqrt (nS j) := by
      rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h4
    have : Real.sqrt (nS j) ≤ (nS j:ℝ)/2 := by nlinarith
    exact (le_abs_self _).trans (hj.trans this)
  have hCL1 : ∀ j,1 ≤ CL j := fun j => Real.one_le_exp (by
    have : (0:ℝ) ≤ ((mTest (nS j):ℝ)+2*Pstar (nS j)+3)*(nS j*testB (nS j)+2*HS j)/nS j := by
      have := one_le_testB (nS j); have := hH0 j; positivity
    positivity)
  have hCLb : ∀ᶠ j in atTop,CL j ≤ Real.exp (226*c*(1+K j^9*u j^2)) := by
    filter_upwards [eK,eN,eH] with j hK hN hHj
    have hw := window_div (n:=nS j) (by omega) hK hHj
    refine Real.exp_le_exp.2 ?_
    have : 1+((mTest (nS j):ℝ)+2*Pstar (nS j)+3)*(nS j*testB (nS j)+2*HS j)/nS j ≤ 226*(1+K j^9*u j^2) := by
      have : (0:ℝ) ≤ K j^9*u j^2 := by have := cutU_nonneg (nS j); positivity
      simp only [K,u]; linarith
    nlinarith
  have hCLc : Coarse nS CL := coarse_of_le_exp hn (C:=226*c) (by positivity) (by
    filter_upwards [hCLb,eK] with j hj hK
    rw [abs_of_pos (show 0 < CL j from Real.exp_pos _)]
    refine hj.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (poly_mono_29 hK (cutU_ge_one hK)).2.1 (by positivity))))
  have hpkb : ∀ᶠ j in atTop,pk j ≤ Real.exp (438*max Cg 0*(1+K j^2*u j)) := by
    filter_upwards [eK] with j hK
    exact Real.exp_le_exp.2 (pk_exponent hK hCg)
  have hp : Coarse nS pk := coarse_of_le_exp hn (C:=438*max Cg 0) (by positivity) (by
    filter_upwards [hpkb,eK] with j hj hK
    rw [abs_of_pos (show 0 < pk j from Real.exp_pos _)]
    have h := poly_mono_29 hK (cutU_ge_one hK)
    exact hj.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (h.1.trans h.2.1) (by positivity))))
  have hBc : Coarse nS (fun j => testB (nS j)) :=
    ((coarse_k hn).add hn (Coarse.const hn 1)).mono (Eventually.of_forall fun j => by
      rw [abs_of_pos (by linarith [one_le_testB (nS j)]),abs_of_nonneg (by positivity)]; exact testB_le _)
  have hB0 : ∀ j,0 ≤ testB (nS j) := fun j => by linarith [one_le_testB (nS j)]
  have hrc : 0 ≤ raiseCost ν 1 := Real.sqrt_nonneg _
  have hX1 : Coarse nS (fun j => x00 (nS j) ν (εS j) (CL j) (testB (nS j)) 1 1) := by
    exact coarse_x00 hn ν hℓ εS CL (fun j => testB (nS j)) (fun _ => 1) (fun _ => 1) hε0 hnε
      (fun j => (Real.exp_pos _)) hCLc hB0 hBc ((Coarse.const hn 1).mono (Eventually.of_forall fun j => by simp))
  have hX2 : Coarse nS (fun j => x00 (nS j) ν (εS j) (CL j) (testB (nS j)) (Dχ/testB (nS j)) 1) := by
    exact coarse_x00 hn ν hℓ εS CL (fun j => testB (nS j)) (fun j => Dχ/testB (nS j)) (fun _ => 1) hε0 hnε
      (fun j => (Real.exp_pos _)) hCLc hB0 hBc (coarse_of_bdd (nS:=nS) hn (C:=Dχ) (Eventually.of_forall fun j => by
        rw [mul_one,abs_of_nonneg (div_nonneg hDχ (hB0 j))]
        exact div_le_self hDχ (one_le_testB _)))
  have hXc : Coarse nS (fun j => 1*(|(nS j:ℝ)*εS j| * raiseCost ν 1)/Real.sqrt (nS j)) := by
    refine coarse_of_bdd (nS:=nS) hn (C:=Real.sqrt ℓ1*raiseCost ν 1) ?_
    filter_upwards [eN] with j hN
    have hn0 : (0:ℝ) < nS j := by have : (4:ℝ) ≤ nS j := by exact_mod_cast hN
                                  linarith
    have hsn := Real.sqrt_pos.2 hn0
    have hss := Real.mul_self_sqrt hn0.le
    have e : |(nS j:ℝ)*εS j|/Real.sqrt (nS j) = Real.sqrt (nS j)*εS j := by
      rw [abs_of_nonneg (mul_nonneg hn0.le (hε0 j)),div_eq_iff hsn.ne']
      nth_rewrite 1 [← hss]; ring
    have hb : Real.sqrt (nS j)*εS j ≤ Real.sqrt ℓ1 := by
      have h2 : (Real.sqrt (nS j)*εS j)^2 ≤ ℓ1 := by
        rw [mul_pow,Real.sq_sqrt hn0.le]; exact hnε j
      exact (le_abs_self _).trans (Real.abs_le_sqrt h2)
    have : (1:ℝ)*(|(nS j:ℝ)*εS j| * raiseCost ν 1)/Real.sqrt (nS j) = Real.sqrt (nS j)*εS j*raiseCost ν 1 := by
      rw [one_mul,mul_div_right_comm,e]
    rw [this,abs_of_nonneg (by have := hε0 j; positivity)]
    exact mul_le_mul_of_nonneg_right hb hrc
  have hKr : ∀ᶠ j in atTop,testKr0 ν ℓ1 (CL j) (nS j) ≤ Real.exp (C1*(1+(cutDegree (nS j):ℝ)^9*cutU (nS j)^2)) := by
    filter_upwards [hCLb,eK] with j hj hK
    have hu := cutU_ge_one hK
    have hP := poly_mono_29 hK hu
    have hX0 : 0 ≤ ℓ1*riseQ ν (CL j)*testB (nS j) := by
      have : 0 ≤ riseQ ν (CL j) := by
        unfold riseQ; have := (mixed_cost_pos (ν:=ν) (Real.exp_pos (c*(1+((mTest (nS j):ℝ)+2*Pstar (nS j)+3)*(nS j*testB (nS j)+2*HS j)/nS j)))).le
        have := physRowConst_nonneg ν; positivity
      have := hB0 j; positivity
    have hX : ℓ1*riseQ ν (CL j)*testB (nS j) ≤ A*CL j*(1+K j) := by
      have h1 := riseQ_le_lin (ν:=ν) (hCL1 j)
      have h2 : testB (nS j) ≤ 1+K j := by have := testB_le (nS j); simp only [K]; linarith
      have h3 : 0 ≤ riseQ ν (CL j) := by
        unfold riseQ; have := (mixed_cost_pos (ν:=ν) (Real.exp_pos (c*(1+((mTest (nS j):ℝ)+2*Pstar (nS j)+3)*(nS j*testB (nS j)+2*HS j)/nS j)))).le
        have := physRowConst_nonneg ν; positivity
      calc ℓ1*riseQ ν (CL j)*testB (nS j) ≤ ℓ1*(riseQ ν 1*CL j)*(1+K j) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hℓ) h2 (hB0 j) (mul_nonneg hℓ (mul_nonneg hQ1 (by linarith [hCL1 j])))
        _ = _ := by ring
    have hK0 : 0 ≤ K j := by linarith
    have hs : Real.sqrt (ℓ1*riseQ ν (CL j)*testB (nS j)) ≤ (1+A)*CL j*(1+K j) := by
      refine (sqrt_le_one_add hX0).trans ?_
      have : 1 ≤ CL j*(1+K j) := by nlinarith [hCL1 j]
      nlinarith
    have hm : 2*(mTest (nS j):ℝ)+4 ≤ 72*(1+K j) := by have := mTest_lin (nS j); simp only [K]; linarith
    have hm0 : (0:ℝ) ≤ 2*(mTest (nS j):ℝ)+4 := by positivity
    have hb : (2*(mTest (nS j):ℝ)+4)*Real.sqrt (ℓ1*riseQ ν (CL j)*testB (nS j)) ≤
        (72*(1+A))*((1+K j)*(1+K j))*CL j := by
      calc _ ≤ (72*(1+K j))*((1+A)*CL j*(1+K j)) := mul_le_mul hm hs (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    have e1 : 72*(1+A) ≤ Real.exp (72*(1+A)) := le_exp_self_tE
    have e2 : (1+K j)*(1+K j) ≤ Real.exp (2*K j) := by
      have := Real.add_one_le_exp (K j)
      rw [show 2*K j = K j+K j by ring,Real.exp_add]; nlinarith
    have e3 : (72*(1+A))*((1+K j)*(1+K j))*CL j ≤ Real.exp (72*(1+A))*Real.exp (2*K j)*Real.exp (226*c*(1+K j^9*u j^2)) :=
      mul_le_mul (mul_le_mul e1 e2 (by positivity) (Real.exp_pos _).le) hj (by linarith [hCL1 j]) (by positivity)
    rw [← Real.exp_add,← Real.exp_add] at e3
    refine hb.trans (e3.trans (Real.exp_le_exp.2 ?_))
    have hq : 0 ≤ K j^9*u j^2 := by positivity
    have hk1 : K j ≤ 1+K j^9*u j^2 := by linarith [hP.1,hP.2.2]
    simp only [C1,K,u] at hk1 hq ⊢
    nlinarith
  have hq : ∀ᶠ j in atTop,(nS j:ℝ)*εS j^2*pk j*testB (nS j) ≤ Real.exp (C1*(1+(cutDegree (nS j):ℝ)^2*cutU (nS j))) := by
    filter_upwards [hpkb,eK] with j hj hK
    have hu := cutU_ge_one hK
    have hP := poly_mono_29 hK hu
    have hK0 : 0 ≤ K j := by linarith
    have h1 : (nS j:ℝ)*εS j^2*pk j*testB (nS j) ≤ ℓ1*pk j*(1+K j) := by
      have := testB_le (nS j)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hnε j) (Real.exp_pos _).le) (by simp only [K]; linarith)
        (hB0 j) (mul_nonneg hℓ (Real.exp_pos _).le)
    have e1 : ℓ1 ≤ Real.exp ℓ1 := le_exp_self_tE
    have e2 : 1+K j ≤ Real.exp (K j) := by linarith [Real.add_one_le_exp (K j)]
    have e3 : ℓ1*pk j*(1+K j) ≤ Real.exp ℓ1*Real.exp (438*max Cg 0*(1+K j^2*u j))*Real.exp (K j) :=
      mul_le_mul (mul_le_mul e1 hj (Real.exp_pos _).le (Real.exp_pos _).le) e2 (by positivity) (by positivity)
    rw [← Real.exp_add,← Real.exp_add] at e3
    refine h1.trans (e3.trans (Real.exp_le_exp.2 ?_))
    have hq : 0 ≤ K j^2*u j := by have := cutU_nonneg (nS j); positivity
    have hk1 : K j ≤ 1+K j^2*u j := by linarith [hP.2.2]
    simp only [C1,K,u] at hk1 hq ⊢
    nlinarith
  exact ⟨C1,hC1,hCL1,hCLc,hp,hBc,hX1,hX2,hXc,hKr,hq,eH⟩

/-- **One coarse size for the recursion of the test** (`recF_unif` with the scales of the test). -/
theorem recF_test (hn : Tendsto nS atTop atTop) {ν : ℝ} {ℓ1 : ℝ} (hℓ : 0 ≤ ℓ1) (εS : ℕ → ℝ)
    (hε0 : ∀ j,0 ≤ εS j) (hnε : ∀ j,(nS j:ℝ)*εS j^2 ≤ ℓ1) {c Cg Dχ : ℝ} (hc : 0 ≤ c) (hDχ : 0 ≤ Dχ)
    (HS : ℕ → ℝ) (hH0 : ∀ j,0 ≤ HS j) (hH : Coarse nS HS) :
    ∃ YS : ℕ → ℝ,Coarse nS YS ∧ ∀ᶠ j in atTop,∀ i ≤ mTest (nS j),∀ l ≤ Pstar (nS j),
      0 ≤ recF (nS j) ν (εS j)
        (coarseB (riseK (nS j) ν (εS j) (Real.exp (c*(1+((mTest (nS j):ℝ)+2*Pstar (nS j)+3)*(nS j*testB (nS j)+2*HS j)/nS j))) (testB (nS j)))
          ((nS j:ℝ)*εS j^2*Real.exp (max Cg 0*((2*mTest (nS j)+5:ℕ):ℝ)*Real.log (2+Tst (nS j)))*testB (nS j))
          (x00 (nS j) ν (εS j) (Real.exp (c*(1+((mTest (nS j):ℝ)+2*Pstar (nS j)+3)*(nS j*testB (nS j)+2*HS j)/nS j))) (testB (nS j)) 1 1))
        (coarseB (riseK (nS j) ν (εS j) (Real.exp (c*(1+((mTest (nS j):ℝ)+2*Pstar (nS j)+3)*(nS j*testB (nS j)+2*HS j)/nS j))) (testB (nS j)))
          ((nS j:ℝ)*εS j^2*Real.exp (max Cg 0*((2*mTest (nS j)+5:ℕ):ℝ)*Real.log (2+Tst (nS j)))*testB (nS j))
          (x00 (nS j) ν (εS j) (Real.exp (c*(1+((mTest (nS j):ℝ)+2*Pstar (nS j)+3)*(nS j*testB (nS j)+2*HS j)/nS j))) (testB (nS j)) (Dχ/testB (nS j)) 1))
        (scTest (nS j)) ((nS j:ℝ)*εS j^2) (Real.exp (max Cg 0*((2*mTest (nS j)+5:ℕ):ℝ)*Real.log (2+Tst (nS j)))) 1
        (|(nS j:ℝ)*εS j| * raiseCost ν 1) i l ∧
      recF (nS j) ν (εS j)
        (coarseB (riseK (nS j) ν (εS j) (Real.exp (c*(1+((mTest (nS j):ℝ)+2*Pstar (nS j)+3)*(nS j*testB (nS j)+2*HS j)/nS j))) (testB (nS j)))
          ((nS j:ℝ)*εS j^2*Real.exp (max Cg 0*((2*mTest (nS j)+5:ℕ):ℝ)*Real.log (2+Tst (nS j)))*testB (nS j))
          (x00 (nS j) ν (εS j) (Real.exp (c*(1+((mTest (nS j):ℝ)+2*Pstar (nS j)+3)*(nS j*testB (nS j)+2*HS j)/nS j))) (testB (nS j)) 1 1))
        (coarseB (riseK (nS j) ν (εS j) (Real.exp (c*(1+((mTest (nS j):ℝ)+2*Pstar (nS j)+3)*(nS j*testB (nS j)+2*HS j)/nS j))) (testB (nS j)))
          ((nS j:ℝ)*εS j^2*Real.exp (max Cg 0*((2*mTest (nS j)+5:ℕ):ℝ)*Real.log (2+Tst (nS j)))*testB (nS j))
          (x00 (nS j) ν (εS j) (Real.exp (c*(1+((mTest (nS j):ℝ)+2*Pstar (nS j)+3)*(nS j*testB (nS j)+2*HS j)/nS j))) (testB (nS j)) (Dχ/testB (nS j)) 1))
        (scTest (nS j)) ((nS j:ℝ)*εS j^2) (Real.exp (max Cg 0*((2*mTest (nS j)+5:ℕ):ℝ)*Real.log (2+Tst (nS j)))) 1
        (|(nS j:ℝ)*εS j| * raiseCost ν 1) i l ≤ YS j := by
  obtain ⟨C1,hC1,hCL1,hCLc,hp,hBc,hX1,hX2,hXc,hKr,hq,-⟩ :=
    test_scale_facts hn hℓ εS hε0 hnε (Cg:=Cg) hc hDχ HS hH0 hH
  have eK : ∀ᶠ j in atTop,(1:ℝ) ≤ cutDegree (nS j) := (cutDegree_seq hn).eventually (eventually_ge_atTop 1)
  have eN : ∀ᶠ j in atTop,4 ≤ nS j := hn.eventually (eventually_ge_atTop 4)
  have hB0 : ∀ j,0 ≤ testB (nS j) := fun j => by linarith [one_le_testB (nS j)]
  have hrc : 0 ≤ raiseCost ν 1 := Real.sqrt_nonneg _
  refine recF_unif hn ν (C1:=C1) (C2:=34) hC1 (by norm_num) hℓ (fun j => mTest (nS j)) (fun j => Pstar (nS j))
    (Eventually.of_forall fun j => mTest_lin _) (fun j => le_rfl) εS (fun j => testB (nS j))
    (fun j => testCL c (HS j) (nS j)) (fun j => testp Cg (nS j)) (fun _ => 1)
    (fun j => Dχ/testB (nS j)) (fun j => |(nS j:ℝ)*εS j| * raiseCost ν 1) (fun _ => 1)
    (fun j => testKr0 ν ℓ1 (testCL c (HS j) (nS j)) (nS j))
    (fun j => ((2*mTest (nS j)+4:ℕ):ℝ)*Real.exp (3*((cutDegree (nS j):ℝ)^8+1))) (fun j => scTest (nS j))
    hε0 hnε hB0 (fun j => (Real.exp_pos _).le) hp (fun _ => zero_le_one) (fun j => div_nonneg hDχ (hB0 j))
    (fun j => mul_nonneg (abs_nonneg _) hrc) (fun _ => zero_le_one) hX1 hX2 hXc ?_ hKr ?_ hq
    (fun j i hi => scTest_le (nS j) hi) (coarse_scTest hn)
  · intro j; unfold testKr0; have := hB0 j; positivity
  · filter_upwards [eK,eN] with j hK hN i hi
    exact (riseK_le (by omega) (by
      unfold riseQ; have := (mixed_cost_pos (ν:=ν) (lt_of_lt_of_le zero_lt_one (hCL1 j))).le
      have := physRowConst_nonneg ν; positivity) (hB0 j) (hnε j) i).trans
      (mul_le_mul_of_nonneg_right (by have : (i:ℝ) ≤ mTest (nS j) := by exact_mod_cast hi
                                      linarith) (Real.sqrt_nonneg _))

end
end SlabHeat3D
