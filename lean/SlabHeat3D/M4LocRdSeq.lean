import SlabHeat3D.M4LocRdNegl
import SlabHeat3D.M4WeakSeq2
import SlabHeat3D.M4DiagSeq
import SlabHeat3D.M4EnergySeq
import SlabHeat3D.M4LamNorm
import SlabHeat3D.M4TestObs
import SlabHeat3D.M4CutChoice
import SlabHeat3D.M4AsympDeg
import SlabHeat3D.M4GradeSmall

/-!
# M4: the localization input of a middle grade along the sequence

Read-back item 2, the input `B_1` of `grade_trial`: along the test sequence the localization
error `|φ(𝒫_jZ_i-(B_{T_*})_{[j]}Z_i)|`, read through the test grade `φ=⟨h_{i+1},E\,·⟩` and
multiplied by `|b_0(2i+4)!|`, is at most `e_1(‖x‖_-+‖Π_W𝒦^*x‖_-)` with `e_1` exponentially small
(`loc_rd_seq`). Per slab this is `loc_rd_slab` with the degree enlarged to `2m+4`, the row radius
`rgCut` beating the four exponential factors (`rgCut_le_inv`), the cube cut `\min(n,M)/3` and the
weak bound of le:gr-weak at the grade (`grWeak2_seq`, through `testF_cSum`). The factorial is
split as `(2i+4)!=w_i^2`: one `w_i` meets the test coefficients (`test_coef_le`), the other is
either coarse (`coarse_facW`) or meets `Z_i` in the energy (`energy_seq`). The three parts:
the negligible part `locRdA` (`negl_locRdA`) times coarse factors; `jT_*^{-2}` times the energy
(`expSmall_Tst_mTest`); and the weak bound `n^{-1/2}e^{C(k+1)^5}` times coarse factors.
-/

namespace SlabHeat3D
open Filter Topology Finset Set Tensor FiniteMin Matrix
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {nS : ℕ → ℕ}

/-- `e^{c(m+2)}(2m+4)T_*^{-2}` is exponentially small, `m=m_{\rm test}`. -/
theorem expSmall_Tst_mTest (hn : Tendsto nS atTop atTop) {c : ℝ} (hc : 0 ≤ c) :
    ExpSmall nS (fun k => Real.exp (c*((mTest (nS k):ℝ)+2))*((2*mTest (nS k)+4:ℕ):ℝ)*Tst (nS k)^(-2:ℝ)) := by
  refine ⟨1,one_pos,?_⟩
  have hu : Tendsto (fun k => cutU (nS k)) atTop atTop := by
    unfold cutU
    exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 2 (cutDegree_seq hn))
  filter_upwards [(cutDegree_seq hn).eventually_ge_atTop 1,hu.eventually_ge_atTop (100*(c+2))] with k hk hu
  have hm := mTest_lin (nS k)
  have hm0 : 0 ≤ (mTest (nS k):ℝ) := Nat.cast_nonneg _
  have hT : Tst (nS k)^(-2:ℝ)=Real.exp (-(2*((cutDegree (nS k):ℝ)*cutU (nS k)))) := by
    unfold Tst; rw [← Real.exp_mul]; congr 1; ring
  have hj : ((2*mTest (nS k)+4:ℕ):ℝ) ≤ Real.exp (2*(mTest (nS k):ℝ)+4) := by
    push_cast; have := Real.add_one_le_exp (2*(mTest (nS k):ℝ)+4); linarith
  have h0 : 0 ≤ Real.exp (c*((mTest (nS k):ℝ)+2))*((2*mTest (nS k)+4:ℕ):ℝ)*Tst (nS k)^(-2:ℝ) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (Real.exp_pos _).le _)
  rw [abs_of_nonneg h0,hT]
  unfold cutError
  have h1 : 0 ≤ (cutDegree (nS k):ℝ)*(cutU (nS k)-100*(c+2)) := mul_nonneg (by linarith) (by linarith)
  have h2 : (c+2)*(mTest (nS k):ℝ) ≤ (c+2)*(34*(1+(cutDegree (nS k):ℝ))) :=
    mul_le_mul_of_nonneg_left hm (by linarith)
  have h3 : 0 ≤ (c+2)*((cutDegree (nS k):ℝ)-1) := mul_nonneg (by linarith) (by linarith)
  calc Real.exp (c*((mTest (nS k):ℝ)+2))*((2*mTest (nS k)+4:ℕ):ℝ)*
        Real.exp (-(2*((cutDegree (nS k):ℝ)*cutU (nS k)))) ≤
      Real.exp (c*((mTest (nS k):ℝ)+2))*Real.exp (2*(mTest (nS k):ℝ)+4)*
        Real.exp (-(2*((cutDegree (nS k):ℝ)*cutU (nS k)))) := by gcongr
    _ = Real.exp ((c+2)*((mTest (nS k):ℝ)+2)-2*((cutDegree (nS k):ℝ)*cutU (nS k))) := by
        rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(1*(cutDegree (nS k):ℝ))) := Real.exp_le_exp.2 (by nlinarith)

/-- A row radius `rgCut H κ τ'` beats `e^Ae^{-τR}` once `A\le2Hκ` and `τ'\le τ`. -/
theorem rgCut_le_inv {A H κ τ τ' : ℝ} (hτ' : 0<τ') (hτ : τ' ≤ τ) (hA : A ≤ 2*H*κ) {n : ℕ} (hn : 0<(n:ℝ)) :
    Real.exp A*Real.exp (-τ*rgCut H κ τ' n) ≤ 1/n := by
  refine le_trans ?_ (rgCut_spec (H:=H) (κ:=κ) hτ' hn)
  rw [← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.2
  have : τ'*(rgCut H κ τ' n:ℝ) ≤ τ*rgCut H κ τ' n := mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg _)
  linarith

/-- The factor `(m_*+2)e^{c(m_*+1)}` of the weighted norm is coarse. -/
theorem coarse_lamFac (hn : Tendsto nS atTop atTop) {c : ℝ} (hc : 0 ≤ c) :
    Coarse nS (fun k => ((mStar (nS k)+2:ℕ):ℝ)*Real.exp (c*((mStar (nS k)+1:ℕ):ℝ))) := by
  refine (coarse_mStar_exp nS hn (C:=c+1) (by linarith)).mono (Eventually.of_forall fun k => ?_)
  have hm0 : 0 ≤ (mStar (nS k):ℝ) := Nat.cast_nonneg _
  rw [abs_of_nonneg (by positivity),abs_of_pos (Real.exp_pos _)]
  push_cast
  have h1 : (mStar (nS k):ℝ)+2 ≤ Real.exp ((mStar (nS k):ℝ)+1) := by
    have := Real.add_one_le_exp ((mStar (nS k):ℝ)+1); linarith
  have h2 : (mStar (nS k):ℝ)+1 ≤ ((mStar (nS k):ℝ)+1)^4 := by
    have : (1:ℝ) ≤ (mStar (nS k):ℝ)+1 := by linarith
    calc (mStar (nS k):ℝ)+1 = ((mStar (nS k):ℝ)+1)^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ this (by norm_num)
  calc ((mStar (nS k):ℝ)+2)*Real.exp (c*((mStar (nS k):ℝ)+1)) ≤
        Real.exp ((mStar (nS k):ℝ)+1)*Real.exp (c*((mStar (nS k):ℝ)+1)) := by gcongr
    _ = Real.exp ((c+1)*((mStar (nS k):ℝ)+1)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 (by linarith))

/-- The arithmetic of the localization reading: the factorial `f=s^2` is split between the test
coefficients and the coarse factor or the energy. -/
theorem loc_arith {b0 ℓ1 f s σ e N L lam w j G F A z T2 E2 X fm Ce φv : ℝ}
    (hb0 : 0 ≤ b0) (hb1 : b0 ≤ ℓ1) (hf : f=s*s) (hs0 : 0 ≤ s) (hσ : 0 ≤ σ) (he0 : 0 ≤ e) (he1 : e ≤ 1/2)
    (hcoef : s*σ ≤ Real.sqrt 2*N) (hNE : N ≤ E2*L) (hNX : N ≤ X*L) (hlam : lam ≤ X*L) (hsfm : s ≤ fm)
    (hz : s*z ≤ Ce+1) (hz0 : 0 ≤ z) (hA : 0 ≤ A) (hj : 0 ≤ j) (hT2 : 0 ≤ T2) (hG : 0 ≤ G) (hF : 0 ≤ F)
    (hw : 0 ≤ w) (hfpos : 0<f) (hL0 : 0 ≤ L) (hlam0 : 0 ≤ lam) (hX0 : 0 ≤ X) (hE20 : 0 ≤ E2)
    (hφ : φv ≤ σ*(1+e)*(A+j*T2*z)+lam*w/f*(j*G*F)) :
    |b0*f| * φv ≤ ℓ1*(fm*Real.sqrt 2*(3/2)*X*A+(3/2)*Real.sqrt 2*(Ce+1)*(E2*j*T2)+X*w*j*G*F)*L := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hsσ : 0 ≤ s*σ := mul_nonneg hs0 hσ
  have hN0 : 0 ≤ N := by nlinarith
  have hfm : 0 ≤ fm := hs0.trans hsfm
  have hCe : 0 ≤ Ce+1 := (mul_nonneg hs0 hz0).trans hz
  have he : 0 ≤ 1+e := by linarith
  rw [abs_of_nonneg (mul_nonneg hb0 hfpos.le)]
  have hexp : f*φv ≤ s*(s*σ)*(1+e)*A+(s*σ)*(1+e)*j*T2*(s*z)+lam*w*(j*G*F) := by
    calc f*φv ≤ f*(σ*(1+e)*(A+j*T2*z)+lam*w/f*(j*G*F)) := mul_le_mul_of_nonneg_left hφ hfpos.le
      _ = f*(σ*(1+e)*(A+j*T2*z))+lam*w*(j*G*F) := by
          rw [mul_add]; congr 1; field_simp
      _ = _ := by rw [hf]; ring
  have t1 : s*(s*σ)*(1+e)*A ≤ fm*(Real.sqrt 2*(X*L))*(3/2)*A := by
    have a1 : s*σ ≤ Real.sqrt 2*(X*L) := hcoef.trans (mul_le_mul_of_nonneg_left hNX h2.le)
    have a2 : s*(s*σ) ≤ fm*(Real.sqrt 2*(X*L)) := mul_le_mul hsfm a1 hsσ hfm
    have a3 : s*(s*σ)*(1+e) ≤ fm*(Real.sqrt 2*(X*L))*(3/2) :=
      mul_le_mul a2 (by linarith) he (mul_nonneg hfm (mul_nonneg h2.le (mul_nonneg hX0 hL0)))
    exact mul_le_mul_of_nonneg_right a3 hA
  have t2 : (s*σ)*(1+e)*j*T2*(s*z) ≤ (Real.sqrt 2*(E2*L))*(3/2)*j*T2*(Ce+1) := by
    have a1 : s*σ ≤ Real.sqrt 2*(E2*L) := hcoef.trans (mul_le_mul_of_nonneg_left hNE h2.le)
    have b0' : 0 ≤ Real.sqrt 2*(E2*L) := mul_nonneg h2.le (mul_nonneg hE20 hL0)
    have a3 : (s*σ)*(1+e) ≤ (Real.sqrt 2*(E2*L))*(3/2) := mul_le_mul a1 (by linarith) he b0'
    have a4 : (s*σ)*(1+e)*j*T2 ≤ (Real.sqrt 2*(E2*L))*(3/2)*j*T2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a3 hj) hT2
    exact mul_le_mul a4 hz (mul_nonneg hs0 hz0) (by positivity)
  have t3 : lam*w*(j*G*F) ≤ (X*L)*w*(j*G*F) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlam hw) (by positivity)
  have hS : 0 ≤ (fm*Real.sqrt 2*(3/2)*X*A+(3/2)*Real.sqrt 2*(Ce+1)*(E2*j*T2)+X*w*j*G*F)*L := by positivity
  calc b0*f*φv = b0*(f*φv) := by ring
    _ ≤ b0*((fm*Real.sqrt 2*(3/2)*X*A+(3/2)*Real.sqrt 2*(Ce+1)*(E2*j*T2)+X*w*j*G*F)*L) := by
        refine mul_le_mul_of_nonneg_left (hexp.trans (le_of_le_of_eq (add_le_add (add_le_add t1 t2) t3) ?_)) hb0
        ring
    _ ≤ ℓ1*((fm*Real.sqrt 2*(3/2)*X*A+(3/2)*Real.sqrt 2*(Ce+1)*(E2*j*T2)+X*w*j*G*F)*L) :=
        mul_le_mul_of_nonneg_right hb1 hS
    _ = _ := by ring

set_option maxHeartbeats 16000000 in
/-- **The localization input of a middle grade along the sequence.** -/
theorem loc_rd_seq (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ} (hℓ : 0<ℓ)
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps 1 C0 (nS k) (a k) (τ k) (z k)) {c : ℝ} (hc : 0 ≤ c) :
    ∃ e1 : ℕ → ℝ,ExpSmall nS e1 ∧ ∀ᶠ k in atTop,
      ∀ C : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,
      SlotSymmetric (matSlot C) → ‖(WithLp.toLp 2 (matSlot C) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 →
      ∀ i ≤ mTest (nS k),∀ r ∈ Icc 0 (testB (nS k)),
      ∀ {ρ : ℝ} {O : symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*(i+1)+1+1) →ₗ[ℂ] (Phase (nS k) (MS k) → ℂ)}
        {E : symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*(i+1)+1+1) ≃ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*(i+1)+1+1)} {Q},
      DiagonalGradeEstimate (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 1 (εS k) ρ O E Q →
      0 ≤ εS k*ρ → εS k*ρ ≤ 1/2 →
      ∀ (x : gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1)))
        (h : ∀ j,SlotArray (SlabCoord (Site (nS k) (MS k))) (2*j+2)) (_ : ∀ j,SlotSymmetric (h j))
        (_ : ∀ j (hj : j ≤ mStar (nS k)),
          (slotObservable one_pos zero_le_one (hε0 k) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
            (h j)).val=((grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨j+1,by omega⟩ x :
              gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1))) :
                MeasureTheory.Lp ℝ 2 (gibbs (nS k) (MS k) 1 1 (εS k)))),
      |(nS k:ℝ)*εS k^2*(((2*(i+1)+2).factorial:ℝ))| *
        |testF E (h (i+1)) (grP (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (Tst (nS k)^C0)
            (a k) (τ k) (z k) (2*i+4)
            (zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
              (testChi (testB (nS k))) C (Pstar (nS k)) i r)-
          cSum (j:=2*i+4) (Bloc (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (Tst (nS k)))
            (zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
              (testChi (testB (nS k))) C (Pstar (nS k)) i r))| ≤
        e1 k*(‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖+
          ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c
            (projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
              (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x))‖) := by
  classical
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := (by positivity : (0:ℝ) ≤ (nS 0:ℝ)*εS 0^2).trans (hnε1 0)
  obtain ⟨κ,τ₀,Qc,A1,A2,Qk,ck,K,c',Q',CH,κ',τL,cE,cF,Ac,hκ,hτ₀,hQ,hA1,hA2,hQk,hck,hK,hc',hQ',hCH,hκ',hτL,
    hcE,hcF,hAc,hloc⟩ := loc_rd_slab one_pos
  obtain ⟨Bd,hBd0,hBd⟩ := dT_uniform one_pos
  obtain ⟨FS,hFc,hF0,hFev⟩ := slabSum_coarse_seq one_pos nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat
  obtain ⟨ξ,Ce,hξ0,-,ηS,-,hEev⟩ := energy_seq one_pos nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat
  obtain ⟨Cw,hCw,hWev⟩ := grWeak2_seq one_pos nS MS εS hn haM hM hε0 hs hε hnε
  have hc0 := Coarse.const (nS:=nS) hn
  -- the scales
  have hTpos : ∀ k,0<Tst (nS k) := fun k => Real.exp_pos _
  have hT1 : ∀ k,1 ≤ Tst (nS k) := fun k => Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _)
    ((Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans (cutU_ge _)))
  have hTc : Coarse nS (fun k => Tst (nS k)) := (coarse_Tstar hn (p:=1) zero_le_one).mono
    (Eventually.of_forall fun k => le_of_eq (by unfold Tst; rw [one_mul]))
  have hH0 : ∀ k,0 ≤ Tst (nS k)^C0 := fun k => Real.rpow_nonneg (hTpos k).le _
  have hsa0 : ∀ k,0 ≤ ∑ t,|a k t| := fun k => sum_nonneg fun _ _ => abs_nonneg _
  have hsa : Coarse nS (fun k => ∑ t,|a k t|) := hco.mono (by
    filter_upwards [hdat] with k hd
    rw [abs_of_nonneg (hsa0 k),abs_of_nonneg (hH0 k)]; exact hd.2.2.1)
  set κs := max κ (max K κ') with hκs
  set τs := min (min τ₀ c') (min τL ck) with hτs
  have hκs0 : 0 ≤ κs := le_max_of_le_left hκ
  have hτs0 : 0<τs := lt_min (lt_min hτ₀ hc') (lt_min hτL hck)
  obtain ⟨RS,hRS⟩ : ∃ RS : ℕ → ℕ,RS=fun k => rgCut (Tst (nS k)^C0+2*Tst (nS k)) κs τs (nS k) := ⟨_,rfl⟩
  have hR : Coarse nS (fun k => (RS k:ℝ)) := by
    rw [hRS]
    exact coarse_rgCut hn (HS:=fun k => Tst (nS k)^C0+2*Tst (nS k)) (fun k => by have := hT1 k; have := hH0 k; linarith)
      (hco.add hn ((hc0 2).mul hn hTc)) hκs0 hτs0
  have hcutA : ∀ k,∀ A,A ≤ 2*(Tst (nS k)^C0+2*Tst (nS k))*κs → ∀ τ',τs ≤ τ' → 0<(nS k:ℝ) →
      Real.exp A*Real.exp (-τ'*RS k) ≤ 1/nS k := fun k A hA τ' hτ' hk => by
    rw [hRS]; exact rgCut_le_inv hτs0 hτ' hA hk
  have hκ1 : κ ≤ κs := le_max_left _ _
  have hK1 : K ≤ κs := (le_max_left _ _).trans (le_max_right _ _)
  have hκ'1 : κ' ≤ κs := (le_max_right _ _).trans (le_max_right _ _)
  have c1 : ∀ᶠ k in atTop,Real.exp (2*Tst (nS k)^C0*κ)*Real.exp (-τ₀*RS k) ≤ 1/nS k := by
    filter_upwards [npos_eventually hn] with k hk
    refine hcutA k _ ?_ _ ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
    have := hT1 k; have := hH0 k
    nlinarith [mul_le_mul_of_nonneg_left hκ1 (hH0 k)]
  have c2 : ∀ᶠ k in atTop,Real.exp (Tst (nS k)*K)*Real.exp (-c'*RS k) ≤ 1/nS k := by
    filter_upwards [npos_eventually hn] with k hk
    refine hcutA k _ ?_ _ ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
    have := hT1 k; have := hH0 k
    nlinarith [mul_le_mul_of_nonneg_left hK1 (hTpos k).le,mul_nonneg (hH0 k) hκs0]
  have c3 : ∀ᶠ k in atTop,Real.exp (4*Tst (nS k)*κ')*Real.exp (-τL*RS k) ≤ 1/nS k := by
    filter_upwards [npos_eventually hn] with k hk
    refine hcutA k _ ?_ _ ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
    have := hT1 k; have := hH0 k
    nlinarith [mul_le_mul_of_nonneg_left hκ'1 (hTpos k).le,mul_nonneg (hH0 k) hκs0]
  have c4 : ∀ᶠ k in atTop,Real.exp (-ck*RS k) ≤ 1/nS k := by
    filter_upwards [npos_eventually hn] with k hk
    have := hcutA k 0 (by have := hT1 k; have := hH0 k; positivity) ck
      ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
    rwa [Real.exp_zero,one_mul] at this
  have hNn := negl_cubeCut hn MS haM (Eventually.of_forall hM)
  -- the degree
  obtain ⟨jS,hjS⟩ : ∃ jS : ℕ → ℕ,jS=fun k => 2*mTest (nS k)+4 := ⟨_,rfl⟩
  have hj : Coarse nS (fun k => (jS k:ℝ)) := by
    rw [hjS]
    exact (((hc0 2).mul hn (coarse_mTest hn)).add hn (hc0 4)).mono
      (Eventually.of_forall fun k => le_of_eq (by push_cast; rfl))
  -- the negligible part
  obtain ⟨AS,hAS⟩ : ∃ AS : ℕ → ℝ,AS=fun k => locRdA 1 (εS k) (Tst (nS k)) (RS k) (min (nS k) (MS k)/3) (jS k) (nS k)
      (Tst (nS k)^C0) (∑ t,|a k t|) Bd (FS k) (cperB 1 (nS k) (jS k) (εS k) Ac (FS k))
      (layerB 1 (εS k) (nS k) ((nS k:ℝ)^(-(1/8:ℝ))) (jS k) (FS k)) κ τ₀ Qc A1 A2 Qk ck K c' Q' CH κ' τL cE cF :=
    ⟨_,rfl⟩
  have hAn : Negl nS AS := by
    rw [hAS]
    exact negl_locRdA hn one_pos jS hj RS (fun k => min (nS k) (MS k)/3) hκ hQ hA1 hA2 hQk hK hQ' hCH hκ' hcE hcF hAc
      hBd0 hℓ10 hε0 hnε1 hsa0 hsa hH0 hco hF0 hFc hT1 hTc hR c1 c2 c3 c4 hNn
  -- the cube factor
  obtain ⟨GS,hGS⟩ : ∃ GS : ℕ → ℝ,GS=fun k => (3/1+3*Tst (nS k))*((1/1^2)^3+cubeErr 1 (Tst (nS k)) (min (nS k) (MS k)/3))/(2*1) :=
    ⟨_,rfl⟩
  have hG0 : ∀ k,0 ≤ GS k := fun k => by
    rw [hGS]; have := hT1 k
    have : 0 ≤ cubeErr 1 (Tst (nS k)) (min (nS k) (MS k)/3) := by unfold cubeErr; positivity
    positivity
  have hGc : Coarse nS GS := by
    have hcu : Negl nS (fun k => cubeErr 1 (Tst (nS k)) (min (nS k) (MS k)/3)) := by
      refine (hNn.mul_coarse hn (((hc0 2).mul hn ((hc0 6).mul hn (((hc0 (1/1^2)).mul hn hTc).add hn (hc0 (2/1^3))))).mul hn
        ((hc0 (1/1)).mul hn (hc0 (4*(1/1^2)^2))))).mono (Eventually.of_forall fun k => le_of_eq ?_)
      congr 1; unfold cubeErr; rw [abs_of_nonneg (by linarith [hT1 k])]; ring
    rw [hGS]
    exact ((((hc0 (3/1)).add hn ((hc0 3).mul hn hTc)).mul hn ((hc0 ((1/1^2)^3)).add hn (hcu.coarse hn))).mul hn
      (hc0 (1/(2*1)))).mono (Eventually.of_forall fun k => le_of_eq (by ring_nf))
  -- the weak factor
  obtain ⟨wS,hwS⟩ : ∃ wS : ℕ → ℝ,wS=fun k => (Real.sqrt (nS k))⁻¹*Real.exp (Cw*((cutDegree (nS k):ℝ)+1)^5) := ⟨_,rfl⟩
  have hw : Negl nS wS := by
    rw [hwS]
    refine ((negl_inv_sqrt hn).mul_coarse hn (coarse_cut11 hn (C:=Cw) hCw)).mono
      (Eventually.of_forall fun k => ?_)
    have hk1 : (1:ℝ) ≤ (cutDegree (nS k):ℝ)+1 := by have := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k)); linarith
    have h5 : ((cutDegree (nS k):ℝ)+1)^5 ≤ ((cutDegree (nS k):ℝ)+1)^11 := pow_le_pow_right₀ hk1 (by norm_num)
    rw [abs_mul,abs_mul,one_div,abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h5 hCw)) (abs_nonneg _)
  -- the weighted-norm factor
  obtain ⟨XS,hXS⟩ : ∃ XS : ℕ → ℝ,XS=fun k => ((mStar (nS k)+2:ℕ):ℝ)*Real.exp (c*((mStar (nS k)+1:ℕ):ℝ)) := ⟨_,rfl⟩
  have hX : Coarse nS XS := by rw [hXS]; exact coarse_lamFac hn hc
  have hfac : Coarse nS (fun k => facW (mTest (nS k))) :=
    coarse_facW hn (fun k => mTest (nS k)) (Eventually.of_forall fun k => show mTest (nS k) ≤ mStar (nS k)+1 by have := mTest_le (nS k); omega)
  -- the rate
  refine ⟨fun k => ℓ1*(facW (mTest (nS k))*Real.sqrt 2*(3/2)*XS k*max (AS k) 0+
      (3/2)*Real.sqrt 2*(Ce+1)*(Real.exp (c*((mTest (nS k):ℝ)+2))*((2*mTest (nS k)+4:ℕ):ℝ)*Tst (nS k)^(-2:ℝ))+
      XS k*wS k*jS k*GS k*FS k),?_,?_⟩
  · have p1 : Negl nS (fun k => max (AS k) 0*(facW (mTest (nS k))*Real.sqrt 2*(3/2)*XS k)) :=
      (hAn.mono (Eventually.of_forall fun k => by
        rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _))).mul_coarse hn
        (((hfac.mul hn (hc0 _)).mul hn (hc0 _)).mul hn hX)
    have p3 : Negl nS (fun k => wS k*(XS k*jS k*GS k*FS k)) :=
      hw.mul_coarse hn (((hX.mul hn hj).mul hn hGc).mul hn hFc)
    have p2 := (expSmall_Tst_mTest hn hc).const_mul hn ((3/2)*Real.sqrt 2*(Ce+1))
    refine (((p1.expSmall hn).add hn p2).add hn (p3.expSmall hn)).const_mul hn ℓ1 |>.mono
      (Eventually.of_forall fun k => le_of_eq ?_)
    congr 1; ring
  -- the bound at each `k`
  filter_upwards [hdat,hFev,hEev,hWev,npos_eventually hn] with k hd hF hE hW hk1
  intro C hCs hC1 i hi r hr ρ O E Q hD hερ0 hερ x h hh exc
  beta_reduce
  have hnr : (0:ℝ) < nS k := by linarith
  have hnpos : 0 < nS k := by exact_mod_cast hnr
  have hT0 : 0 ≤ Tst (nS k) := (hTpos k).le
  have him : i+1 ≤ mStar (nS k) := by have := mTest_le (nS k); omega
  set Z := zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
    (testChi (testB (nS k))) C (Pstar (nS k)) i r with hZ
  have hFZ := hF (WithLp.toLp 2 (matSlot C)) hCs hC1 i hi r hr
  have hsq : ‖facW i • Z‖^2 ≤ Ce := by
    have h1 := (hE (WithLp.toLp 2 (matSlot C)) hCs hC1).1 r hr
    unfold testE at h1
    refine le_trans ?_ (le_trans (Finset.single_le_sum (fun j _ => ?_)
      (Finset.mem_range.2 (show i < mTest (nS k)+1 by omega))) h1)
    all_goals first
      | exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith))
      | positivity
  have hEZ : ‖facW i • Z‖ ≤ Ce+1 := by nlinarith [sq_nonneg (‖facW i • Z‖-1),norm_nonneg (facW i • Z)]
  have hsz : ‖facW i • Z‖=facW i*‖Z‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (facW_pos i)]
  set Lx := ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖ with hLx
  set Lv := ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c
    (projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
      (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x))‖ with hLv
  set lam := ‖x‖+‖projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
      (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x)‖ with hlamd
  have weak := fun Y => hW x h hh exc i (by omega) Y
  have hφδ := fun Y => testF_cSum (hε0 k) (hs k) (mStar (nS k)) (i+1) him hD x (hh (i+1)) (exc (i+1) him) weak Y
  have hφ := fun W => testF_le hερ0 hD (h (i+1)) W
  have hM1 : 1 ≤ MS k := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hcφ0 : 0 ≤ Real.sqrt (∑ t,h (i+1) t^2)*(1+εS k*ρ) := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hL := hloc (nS k) (MS k) hnpos (hε0 k) (hs k) hT0 (a k) (τ k) (z k) hd.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hBd0
    (hBd _ hT0) (hH0 k) hd.2.2.2.1 (cubeCut_props hM1).1 (cubeCut_props hM1).2 (RS k) (j:=2*i+4) (j':=jS k)
    (by subst hjS; dsimp only; omega) Z hFZ (testF E (h (i+1))) hφ hφδ (by positivity) hcφ0
  have hL2 : |testF E (h (i+1)) (grP (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
      (Tst (nS k)^C0) (a k) (τ k) (z k) (2*i+4) Z-
      cSum (j:=2*i+4) (Bloc (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (Tst (nS k))) Z)| ≤
      Real.sqrt (∑ t,h (i+1) t^2)*(1+εS k*ρ)*(max (AS k) 0+(jS k:ℝ)*Tst (nS k)^(-2:ℝ)*‖Z‖)+
      lam*wS k/((2*(i+1)+2).factorial:ℝ)*((jS k:ℝ)*GS k*FS k) := by
    refine hL.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hcφ0) (le_of_eq ?_))
    · rw [hAS]; exact le_max_left _ _
    · rw [hGS,hwS]
  have hcoef : facW i*Real.sqrt (∑ t,h (i+1) t^2) ≤
      Real.sqrt 2*‖grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨i+1+1,by omega⟩ x‖ := by
    have := test_coef_le (hε0 k) hD hερ (hh (i+1))
      (N:=‖grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨i+1+1,by omega⟩ x‖)
      (le_of_eq (by rw [exc (i+1) him]; try rfl))
    have e : ((2*i+4).factorial:ℝ)=((2*(i+1)+2).factorial:ℝ) := by rw [show 2*(i+1)+2=2*i+4 by ring]
    unfold facW; rw [e]; exact this
  have hNL : ‖grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨i+1+1,by omega⟩ x‖ ≤
      Real.exp (c*((i+1+1:ℕ):ℝ))*Lx :=
    grV_le_lamI one_pos zero_le_one (hε0 k) (mStar (nS k)) c ⟨i+1+1,by omega⟩ x
  have hLx0 : 0 ≤ Lx := norm_nonneg _
  have hLv0 : 0 ≤ Lv := norm_nonneg _
  have hE2 : Real.exp (c*((i+1+1:ℕ):ℝ)) ≤ Real.exp (c*((mTest (nS k):ℝ)+2)) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc)
    have : i ≤ mTest (nS k) := hi
    have : ((i:ℕ):ℝ) ≤ mTest (nS k) := by exact_mod_cast this
    push_cast at this ⊢; linarith
  have hXb : Real.exp (c*((i+1+1:ℕ):ℝ)) ≤ XS k := by
    rw [hXS]
    calc Real.exp (c*((i+1+1:ℕ):ℝ)) ≤ Real.exp (c*((mStar (nS k)+1:ℕ):ℝ)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast (show i+1+1 ≤ mStar (nS k)+1 by omega)) hc)
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (by norm_cast; omega)
  have hNE : ‖grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨i+1+1,by omega⟩ x‖ ≤
      Real.exp (c*((mTest (nS k):ℝ)+2))*(Lx+Lv) :=
    hNL.trans (mul_le_mul hE2 (by linarith) hLx0 (Real.exp_pos _).le)
  have hX0 : 0 ≤ XS k := (Real.exp_pos _).le.trans hXb
  have hNX : ‖grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨i+1+1,by omega⟩ x‖ ≤
      XS k*(Lx+Lv) :=
    hNL.trans (mul_le_mul hXb (by linarith) hLx0 hX0)
  have hlam : lam ≤ XS k*(Lx+Lv) := by
    have h1 := norm_le_lamI one_pos zero_le_one (hε0 k) (mStar (nS k)) hc x
    have h2 := norm_le_lamI one_pos zero_le_one (hε0 k) (mStar (nS k)) hc
      (projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
        (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x))
    rw [hXS]
    calc lam ≤ ((mStar (nS k)+2:ℕ):ℝ)*Real.exp (c*((mStar (nS k)+1:ℕ):ℝ))*Lx+
          ((mStar (nS k)+2:ℕ):ℝ)*Real.exp (c*((mStar (nS k)+1:ℕ):ℝ))*Lv := add_le_add h1 h2
      _ = _ := by ring
  have hfs : ((2*(i+1)+2).factorial:ℝ)=facW i*facW i := by
    rw [← sq,facW_sq,show 2*(i+1)+2=2*i+4 by ring]
  have ej : ((2*mTest (nS k)+4:ℕ):ℝ)=(jS k:ℝ) := by rw [hjS]
  have hw0 : 0 ≤ wS k := by rw [hwS]; positivity
  rw [ej]
  exact loc_arith (by positivity) (hnε1 k) hfs (facW_pos i).le (Real.sqrt_nonneg _) hερ0 hερ hcoef hNE hNX hlam
    (facW_mono hi) (hsz ▸ hEZ) (norm_nonneg _) (le_max_right _ _) (Nat.cast_nonneg _)
    (Real.rpow_nonneg hT0 _) (hG0 k) (hF0 k) hw0 (by positivity) (by linarith) (by positivity) hX0
    (Real.exp_pos _).le hL2

end
end SlabHeat3D
