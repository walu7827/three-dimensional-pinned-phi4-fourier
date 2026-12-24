import SlabHeat3D.M4DirTermDt

/-!
# M4: one symbol term at one time, `nD_BS-∂_tS` on one leg

directional.tex, le:dir-transport, one leg and one term of the symbol at a frozen remaining time: the
transport of the realization with its homological correction, `n·D_B(A+H/n)`, minus the time derivative
`A_t+H_t/n` (coefficients `∂_tc`, `∂_t∂_xc`), is at most the readout `[v∂_xa]-[∂_ta]` plus the
face band, the potential tail, the small terms and a face weight, with constants independent of the
slab, of `ε≤e_0` and of the precision `δ`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Set
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- **Operator-norm bound of a form on the slab coordinates**. -/
theorem opn_bil_J (X : Matrix J J ℝ) (a : J → ℝ) : |bil X a a| ≤ ‖X‖*wsum (fun _ => 1) a := by
  have e : bil X a a=a ⬝ᵥ (X *ᵥ a) := by
    simp only [bil,dotProduct,mulVec,mul_sum]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have cs := abs_real_inner_le_norm (WithLp.toLp 2 a : EuclideanSpace ℝ J) (WithLp.toLp 2 (X *ᵥ a))
  have hi : inner ℝ (WithLp.toLp 2 a : EuclideanSpace ℝ J) (WithLp.toLp 2 (X *ᵥ a))=a ⬝ᵥ (X *ᵥ a) := by
    simp only [PiLp.inner_apply,dotProduct]
    exact sum_congr rfl fun x _ => by rw [real_inner_eq_re_inner]; simp [mul_comm]
  rw [hi] at cs
  have hx : FiniteMin.en (X *ᵥ a) ≤ ‖X‖*FiniteMin.en a := by
    have := X.l2_opNorm_mulVec (WithLp.toLp 2 a)
    simpa [FiniteMin.en] using this
  have ha := FiniteMin.en_sq a
  have na : 0 ≤ FiniteMin.en a := norm_nonneg _
  have s1 : a ⬝ᵥ a=wsum (fun _ => 1) a := by
    simp [dotProduct,sq,wsum,Fintype.sum_sum_type]
  rw [e,← s1,← ha]
  calc |a ⬝ᵥ (X *ᵥ a)| ≤ FiniteMin.en a*FiniteMin.en (X *ᵥ a) := cs
    _ ≤ FiniteMin.en a*(‖X‖*FiniteMin.en a) := mul_le_mul_of_nonneg_left hx na
    _=‖X‖*FiniteMin.en a^2 := by ring

theorem faceWt_anti {σ σ' : ℝ} (h : σ ≤ σ') (y : J → ℝ) :
    wsum (faceWt (n:=n) (M:=M) σ') y ≤ wsum (faceWt σ) y :=
  wsum_mono' (fun l => by
    unfold faceWt; have : (0:ℝ) ≤ faceDepth l := Nat.cast_nonneg _
    exact Real.exp_le_exp.mpr (by nlinarith)) y

set_option maxHeartbeats 4000000 in
/-- **One term at one time: `nD_BS-∂_tS` on one leg** (le:dir-transport, one leg, one term of the symbol,
`S` carrying the realization with its homological correction `A+H/n`). -/
theorem term_step {ν : ℝ} (hν : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he00 : 0 ≤ e0) (C A : ℝ) (R : ℕ) :
    ∃ α σ Kb Kt K0 Kf : ℝ,0<α ∧ 0<σ ∧ 0 ≤ Kb ∧ 0 ≤ Kt ∧ 0 ≤ K0 ∧ 0 ≤ Kf ∧
    ∀ {δ : ℝ},0<δ → ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R+1)<n+1 →
    ∀ {g g1 g2 h h1 h2 gt gt1 gt2 ht ht1 ht2 : ℝ → ℝ},(∀ x,HasDerivAt g (g1 x) x) → (∀ x,HasDerivAt g1 (g2 x) x) →
      (∀ x,HasDerivAt h (h1 x) x) → (∀ x,HasDerivAt h1 (h2 x) x) →
      (∀ x,HasDerivAt gt (gt1 x) x) → (∀ x,HasDerivAt gt1 (gt2 x) x) →
      (∀ x,HasDerivAt ht (ht1 x) x) → (∀ x,HasDerivAt ht1 (ht2 x) x) →
      (∀ x ∈ Icc (-1:ℝ) 2,|g x| ≤ C ∧ |g1 x| ≤ C ∧ |g2 x| ≤ C ∧ |h x| ≤ C ∧ |h1 x| ≤ C ∧ |h2 x| ≤ C) →
      (∀ x ∈ Icc (-1:ℝ) 2,|gt x| ≤ C ∧ |gt1 x| ≤ C ∧ |gt2 x| ≤ C ∧ |ht x| ≤ C ∧ |ht1 x| ≤ C ∧ |ht2 x| ≤ C) →
    ∀ {fE fO : ℤ → Face M → ℝ},PtSum A R fE → PtSum A R fO → (∀ p x,fE (-p) (-x)=fE p x) →
      (∀ p x,fO (-p) (-x)=-fO p x) →
    let U := hartreeEnergyRoot n M hν zero_le_one hε hs
    let E := midK n g fE
    let O := midK n h fO
    let mE := midK n (fun y => 1*clampF g1 y) (ndiff fE)
    let mO := midK n (fun y => 1*clampF h1 y) (ndiff fO)
    let Am := Dm (n:=n) (M:=M) ν*physM mE mO*Dm ν
    let H : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ := (1/4:ℝ) • ((Am*rotS-rotS*Am)*Wm ν)
    let mEt := midK n (fun y => 1*clampF gt1 y) (ndiff fE)
    let mOt := midK n (fun y => 1*clampF ht1 y) (ndiff fO)
    let Amt := Dm (n:=n) (M:=M) ν*physM mEt mOt*Dm ν
    let Ht : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ := (1/4:ℝ) • ((Amt*rotS-rotS*Amt)*Wm ν)
    let Bg := (energyDriftMatrix U)ᵀ
    let σE : SlabGrid n M × Bool → ℂ := fun β => waveSign β.2*((fourier 1 (gridAngle β.1.1)).im/
      (bareFrequency ν (gridPoint 0 β.1):ℂ))*((bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat (wrapP fE) β.1)
    let σO : SlabGrid n M × Bool → ℂ := fun β => waveSign β.2*((fourier 1 (gridAngle β.1.1)).im/
      (bareFrequency ν (gridPoint 0 β.1):ℂ))*(-(Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*
        perHat (wrapP fO) β.1))
    let RD := (1/2:ℝ) • (posJ (fun y => 1*clampF g1 y)*polMat σE+polMat σE*posJ (fun y => 1*clampF g1 y))+
      (1/2:ℝ) • (posJ (fun y => 1*clampF h1 y)*polMat σO+polMat σO*posJ (fun y => 1*clampF h1 y))
    let τE : SlabGrid n M × Bool → ℂ := fun β => (bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat (wrapP fE) β.1
    let τO : SlabGrid n M × Bool → ℂ := fun β =>
      -(Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*perHat (wrapP fO) β.1)
    let RDt := (1/2:ℝ) • (posJ (fun y => 1*clampF gt y)*polMat τE+polMat τE*posJ (fun y => 1*clampF gt y))+
      (1/2:ℝ) • (posJ (fun y => 1*clampF ht y)*polMat τO+polMat τO*posJ (fun y => 1*clampF ht y))
    let X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
      (n:ℝ) • (Bgᵀ*realMat U E O+realMat U E O*Bg)+(Bgᵀ*H+H*Bg)-
        (realMat U (midK n gt fE) (midK n ht fO)+(1/(n:ℝ)) • Ht)
    ∀ y : SlabCoord (Site n M) → ℝ,bil X y y ≤ bil (RD-RDt) y y+(n:ℝ)*Kb*wsum (bandW (R+1)) (dmv U y)+
      (n:ℝ)*ε*Kt*wsum (endWeight α) (dmv U y)+
      K0*(1/n+ε+δ+ε^2/δ)*(wsum (fun _ => 1) y+wsum (fun _ => 1) (dmv U y))+
      Kf*(1+1/δ)*wsum (faceWt σ) y := by
  obtain ⟨α,σ1,Kb,Kt,K1,Kf1,hα,hσ1,hKb,hKt,hK1,hKf1,tr⟩ := transport_term hν he0 he00 C A R
  obtain ⟨σ2,K2,Kf2,hσ2,hK2,hKf2,rd⟩ := readout_term hν he0 he00 C A R
  obtain ⟨t,s,Q,Qi,AU,K1',KF,ht,hts,hQ,hQi,h11,h1F,hb⟩ := bare_consts hν
  by_cases hAC : 0 ≤ A ∧ 0 ≤ C
  swap
  · refine ⟨α,1,0,0,0,0,hα,one_pos,le_rfl,le_rfl,le_rfl,le_rfl,?_⟩
    intro δ hδ n M _ ε hε hs he hR g g1 g2 h h1 h2 gt gt1 gt2 ht ht1 ht2 dg dg1 dh dh1 dgt dgt1 dht dht1 hC hCt
      fE fO pE pO hsE hsO
    exfalso; exact hAC ⟨ptsum_mass pE,(abs_nonneg _).trans (hC 0 (by norm_num)).1⟩
  obtain ⟨hA0,hC0⟩ := hAC
  obtain ⟨aU,haUd⟩ : ∃ x : ℝ,x=Q*(2*(1+1/(t/2)))^3 := ⟨_,rfl⟩
  obtain ⟨aq,haqd⟩ : ∃ x : ℝ,x=Qi*(2*(1+1/(t/2)))^3 := ⟨_,rfl⟩
  obtain ⟨KH,hKHd⟩ : ∃ x : ℝ,x=(1/2)*((2*(aU+1))*(2*(4*(C*(2*A))))*(2*(aU+1)))*4*(2*(2*aq)) := ⟨_,rfl⟩
  have haU : 0 ≤ aU := by rw [haUd]; positivity
  have haq : 0 ≤ aq := by rw [haqd]; positivity
  have hKH : 0 ≤ KH := by rw [hKHd]; positivity
  refine ⟨α,min σ1 σ2,Kb,Kt,K1+K2+KH,Kf1+Kf2,hα,lt_min hσ1 hσ2,hKb,hKt,by positivity,by positivity,?_⟩
  intro δ hδ n M _ ε hε hs heε hR g g1 g2 h h1 h2 gt gt1 gt2 ht' ht1 ht2 dg dg1 dh dh1 dgt dgt1 dht dht1 hC hCt
    fE fO pE pO hsE hsO
  dsimp only
  intro y
  obtain ⟨hUt,hUs,hi,-,-,-⟩ := hb n M R
  have hn1 : (1:ℝ) ≤ n := by have : 1 ≤ n := by omega
                             exact_mod_cast this
  have T := tr hδ n M ε hε hs heε hR dg dg1 dh dh1 hC pE pO hsE hsO
  dsimp only at T
  have Rd := rd hδ n M ε hε hs heε hR dgt dht (fun x hx => ⟨(hCt x hx).1,(hCt x hx).2.1,(hCt x hx).2.2.2.1,
    (hCt x hx).2.2.2.2.1⟩) pE pO
  dsimp only at Rd
  -- the correction `H_t`
  have pE' := ptsum_ndiff pE
  have pO' := ptsum_ndiff pO
  have gEt := gm_clampF (n:=n) dgt1 (fun x hx => ⟨(hCt x hx).2.1,(hCt x hx).2.2.1⟩) pE'
  have gOt := gm_clampF (n:=n) dht1 (fun x hx => ⟨(hCt x hx).2.2.2.2.1,(hCt x hx).2.2.2.2.2⟩) pO'
  have sEt := midK_sums gEt
  have sOt := midK_sums gOt
  have hHt := hcorr_norm (rc_decay _ hQ ht hUt) (rc_decay _ hQi ht hi) ⟨sEt.1,sEt.2⟩ ⟨sOt.1,sOt.2⟩
  dsimp only at hHt
  rw [← haUd,← haqd,← hKHd] at hHt
  obtain ⟨S,hSd⟩ : ∃ x : ℝ,x=1/(n:ℝ)+ε+δ+ε^2/δ := ⟨_,rfl⟩
  have i1 : 0 ≤ 1/(n:ℝ) := by positivity
  have i2 : 0 ≤ ε^2/δ := by positivity
  have hS1 : 1/(n:ℝ)+ε+δ ≤ S := by rw [hSd]; linarith only [i2]
  have hS1' : 1/(n:ℝ) ≤ S := by rw [hSd]; linarith only [i2,hε,hδ]
  have hS0 : 0 ≤ S := le_trans i1 hS1'
  have p1 := wsum_nonneg' (fun _ => zero_le_one) y
  have p1d := wsum_nonneg' (fun _ => zero_le_one) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y)
  have hB : -((1/(n:ℝ))*bil ((1/4:ℝ) • ((Dm (n:=n) (M:=M) ν*physM (midK n (fun y => 1*clampF gt1 y) (ndiff fE))
      (midK n (fun y => 1*clampF ht1 y) (ndiff fO))*Dm ν*rotS-rotS*(Dm ν*physM (midK n (fun y => 1*clampF gt1 y)
      (ndiff fE)) (midK n (fun y => 1*clampF ht1 y) (ndiff fO))*Dm ν))*Wm ν)) y y) ≤
      KH*S*(wsum (fun _ => 1) y+wsum (fun _ => 1) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y)) := by
    have b1 := opn_bil_J ((1/4:ℝ) • ((Dm (n:=n) (M:=M) ν*physM (midK n (fun y => 1*clampF gt1 y) (ndiff fE))
      (midK n (fun y => 1*clampF ht1 y) (ndiff fO))*Dm ν*rotS-rotS*(Dm ν*physM (midK n (fun y => 1*clampF gt1 y)
      (ndiff fE)) (midK n (fun y => 1*clampF ht1 y) (ndiff fO))*Dm ν))*Wm ν)) y
    generalize bil ((1/4:ℝ) • ((Dm (n:=n) (M:=M) ν*physM (midK n (fun y => 1*clampF gt1 y) (ndiff fE))
      (midK n (fun y => 1*clampF ht1 y) (ndiff fO))*Dm ν*rotS-rotS*(Dm ν*physM (midK n (fun y => 1*clampF gt1 y)
      (ndiff fE)) (midK n (fun y => 1*clampF ht1 y) (ndiff fO))*Dm ν))*Wm ν)) y y=B at b1 ⊢
    generalize ‖(1/4:ℝ) • ((Dm (n:=n) (M:=M) ν*physM (midK n (fun y => 1*clampF gt1 y) (ndiff fE))
      (midK n (fun y => 1*clampF ht1 y) (ndiff fO))*Dm ν*rotS-rotS*(Dm ν*physM (midK n (fun y => 1*clampF gt1 y)
      (ndiff fE)) (midK n (fun y => 1*clampF ht1 y) (ndiff fO))*Dm ν))*Wm ν)‖=Hn at b1 hHt
    generalize wsum (fun _ => (1:ℝ)) y=W1 at b1 p1 ⊢
    generalize wsum (fun _ => (1:ℝ)) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y)=W1d at p1d ⊢
    have h1 : -B ≤ KH*W1 := by
      have := neg_abs_le B
      have := mul_le_mul_of_nonneg_right hHt p1
      linarith
    have h2 : -((1/(n:ℝ))*B) ≤ KH*(1/n)*W1 := by
      have := mul_le_mul_of_nonneg_left h1 i1
      linarith
    have h3 : KH*(1/(n:ℝ))*W1 ≤ KH*S*(W1+W1d) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hS1' hKH) (by linarith) p1 (mul_nonneg hKH hS0)
    linarith
  -- the face weights
  have w1 := faceWt_anti (n:=n) (M:=M) (min_le_left σ1 σ2) y
  have w2 := faceWt_anti (n:=n) (M:=M) (min_le_right σ1 σ2) y
  have T' := T y
  have R' := (abs_le.mp (Rd y)).1
  have w1' := mul_le_mul_of_nonneg_left w1 (by positivity : 0 ≤ Kf1*(1+1/δ))
  have w2' := mul_le_mul_of_nonneg_left w2 (by positivity : 0 ≤ Kf2*(1+1/δ))
  have k2 : K2*(1/n+ε+δ)*wsum (fun _ => 1) y ≤
      K2*S*(wsum (fun _ => 1) y+wsum (fun _ => 1) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hS1 hK2) (by linarith) p1 (mul_nonneg hK2 hS0)
  rw [← hSd]
  simp only [bil_sub,bil_add,bil_smul] at T' R' hB ⊢
  have e1 : (K1+K2+KH)*S*(wsum (fun _ => 1) y+wsum (fun _ => 1) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y))=
      K1*S*(wsum (fun _ => 1) y+wsum (fun _ => 1) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y))+
      K2*S*(wsum (fun _ => 1) y+wsum (fun _ => 1) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y))+
      KH*S*(wsum (fun _ => 1) y+wsum (fun _ => 1) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y)) := by ring
  have e2 : (Kf1+Kf2)*(1+1/δ)*wsum (faceWt (min σ1 σ2)) y=
      Kf1*(1+1/δ)*wsum (faceWt (min σ1 σ2)) y+Kf2*(1+1/δ)*wsum (faceWt (min σ1 σ2)) y := by ring
  rw [← hSd] at T'
  linarith only [T',R',hB,w1',w2',k2,e1,e2]

end
end SlabHeat3D
