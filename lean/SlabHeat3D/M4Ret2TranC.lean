import SlabHeat3D.M4Ret2CorrL

/-!
# M4, pr:dir-energy: le:dir-transport on tensors with the corrected weight

`dir_transport_ten` for the weight `S+\frac1n\mathrm{sym}K` (`tensor_corr` in place of `tensor_absorb`):
the right side gains `∑_rW_r(B^TK+KB-\frac1n\mathrm{sym}K')`, the leg constants become `(7/4)^{j-1}` and
`(1/4)^{j-1}`, and the face weight is paid as before by le:dir-face (third bound).
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor EulerSum

variable {ι : Type}

set_option maxHeartbeats 4000000 in
/-- **le:dir-transport with the second-line correction in the weight.** -/
theorem dir_transport_tenC {ν : ℝ} (hν : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he00 : 0 ≤ e0) (S : Finset ι) {T1 : ℝ}
    (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) (A : ℝ) (R : ℕ) :
    ∃ K Cn b η₀ Cf : ℝ,0 ≤ K ∧ 0 ≤ Cn ∧ 0<b ∧ 0<η₀ ∧ 0 ≤ Cf ∧
    ∀ {δb : ℝ},0<δb → ∃ τ1 KH : ℝ,0<τ1 ∧ 0 ≤ KH ∧ ∀ {τ : ℝ},0 ≤ τ → τ ≤ τ1 → ∀ {δ : ℝ},0<δ →
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R+1)<n+1 → 2 ≤ n →
    ∀ (c0 : ℝ),(∀ i,|3*ε*(hartreeProfile n M hν zero_le_one hε hs i-c0)| ≤ η₀) →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R (fE i) ∧ PtSum A R (fO i) ∧
      (∀ p x,fE i (-p) (-x)=fE i p x) ∧ ∀ p x,fO i (-p) (-x)=-fO i p x) →
    let U := hartreeEnergyRoot n M hν zero_le_one hε hs
    let B := (energyDriftMatrix U)ᵀ
    ∃ Hb : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,Hbᵀ=Hb ∧
    (∀ x z : SlabCoord (Site n M) → ℝ,|bil Hb x z| ≤ (KH/2)*(∑ w,x w^2+∑ w,z w^2)) ∧
    (∀ y : SlabCoord (Site n M) → ℝ,|bil Hb y y| ≤ KH*∑ l ∈ Finset.range (2*R+5),faceMom U y l^2) ∧
    (∃ cb : ℕ → ℝ,(∀ l,|cb l| ≤ KH) ∧ Hb=∑ l ∈ Finset.range (2*R+3),cb l • faceHM B l) ∧
    let Sw := fun t => 1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • ((B^(2*R+4))ᵀ*B^(2*R+4)))
    let Ss := fun t => (1/2:ℝ) • (Sw t+(Sw t)ᵀ)
    ∀ t ∈ Set.Icc 0 T0,t ≠ T1 →
    let S' := (1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ)
    let a := τ*K*(n*ε+1+1/δ)
    let s := τ*K*(1/n+ε+δ+ε^2/δ+n*ε^3)
    ∀ {Kc : ℝ → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
      {Kc' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} {κ : ℝ},EDeriv Kc Kc' t →
      (∀ y,|bil (Kc t) y y| ≤ κ*∑ x,y x^2) → κ/n ≤ 1/4 →
    let Sn := Ss t+(1/(n:ℝ)) • symP (Kc t)
    let Sn' := S'+(1/(n:ℝ)) • symP Kc'
    ((Ss t)ᵀ=Ss t ∧ (Ss t).PosSemidef ∧ (Ss t-(1/2:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)).PosSemidef ∧
      ((3/2:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-Ss t).PosSemidef) ∧
    ∀ {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j),
    HasDerivAt (fun t => inner ℝ (prodOp (fun _ => Ss t+(1/(n:ℝ)) • symP (Kc t)) Z) Z) (∑ r,wLeg Sn r Sn' Z) t ∧
    (n:ℝ)*(inner ℝ (prodOp (fun _ => Sn) (cSum B Z)) Z+inner ℝ (prodOp (fun _ => Sn) Z) (cSum B Z))-
      ∑ r,wLeg Sn r Sn' Z ≤
      ∑ r,wLeg Sn r (τ • symRD ν T1 S c d fE fO t+(Bᵀ*Kc t+Kc t*B)-(1/(n:ℝ)) • symP Kc') Z-
        (n-a*(7/4)^(j-1)*Cf*j*4^(j-1))*∑ r,wLeg Sn r faceGamma Z+
        a*(7/4)^(j-1)*Cf*∑ r,‖legOp (depthFace (n:=n) (M:=M) b) r (cSum B Z)‖^2+s*(7/4)^(j-1)*(j*‖Z‖^2) ∧
    (1/4)^(j-1)*∑ r,‖legOp (faceGamma (n:=n) (M:=M)) r Z‖^2 ≤ ∑ r,wLeg Sn r faceGamma Z := by
  obtain ⟨σ,K,Cn,hσ,hK,hCn,dy⟩ := dir_transport_y hν he0 he00 S T0 hc A R
  obtain ⟨b,hb,η₀,hη₀,Cf,hCf,third⟩ := dir_face_third hν (κ:=σ/2) (by linarith)
  refine ⟨K,Cn,b,η₀,Cf,hK,hCn,hb,hη₀,hCf,fun {δb} hδb => ?_⟩
  obtain ⟨τ1,KH,hτ1,hKH,dy2⟩ := dy hδb
  refine ⟨τ1,KH,hτ1,hKH,fun {τ} hτ hτ1' {δ} hδ n M _ ε hε hs heε hR hn2 c0 hv fE fO hf => ?_⟩
  obtain ⟨Hb,hHb,hHo,hHf,hHs,dy3⟩ := dy2 hτ hτ1' hδ n M ε hε hs heε hR hf
  refine ⟨Hb,hHb,hHo,hHf,hHs,?_⟩
  intro Sw Ss t ht hT S' a s Kc Kc' κ hKd hKb hKn Sn Sn'
  obtain ⟨h1,h2,h3,h4⟩ := dy3 t ht hT
  have hbd0 : ∀ y,(1/2)*bil (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) y y ≤ bil (Ss t) y y ∧
      bil (Ss t) y y ≤ (3/2)*bil (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) y y := fun y => by
    rw [bil_one_wsum]; constructor <;> linarith [(h2 y).1,(h2 y).2]
  have h1T : (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ=1 := transpose_one
  have h0 : ∀ y,0 ≤ bil (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) y y := fun y => by
    rw [bil_one_sq]; exact sum_nonneg fun _ _ => sq_nonneg _
  have sA : ∀ (A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (c : ℝ),Aᵀ=A → (A-c • 1)ᵀ=A-c • 1 ∧ (c • 1-A)ᵀ=c • 1-A :=
    fun A c hA => ⟨by rw [transpose_sub,hA,transpose_smul,h1T],by rw [transpose_sub,hA,transpose_smul,h1T]⟩
  have q1 : ∀ y,0 ≤ bil (Ss t-(1/2:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)) y y := fun y => by
    have := (hbd0 y).1
    rw [bil_sub,bil_smul (1/2:ℝ) 1]; linarith
  have q2 : ∀ y,0 ≤ bil ((3/2:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-Ss t) y y := fun y => by
    have := (hbd0 y).2
    rw [bil_sub,bil_smul (3/2:ℝ) 1]; linarith
  refine ⟨⟨h1,psd_of_bil h1 fun y => by nlinarith [(hbd0 y).1,h0 y],
    psd_of_bil (sA _ _ h1).1 q1,psd_of_bil (sA _ _ h1).2 q2⟩,fun {j} Z => ?_⟩
  have hn : 0<n := by omega
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hδi : 0 ≤ 1/δ := by positivity
  have ha : 0 ≤ a := by
    have : 0 ≤ (n:ℝ)*ε := mul_nonneg hn0 hε
    exact mul_nonneg (mul_nonneg hτ hK) (by linarith)
  have hsn : 0 ≤ s := by
    have : 0 ≤ ε^2/δ := by positivity
    have : 0 ≤ (n:ℝ)*ε^3 := mul_nonneg hn0 (pow_nonneg hε 3)
    have : 0 ≤ 1/(n:ℝ) := by positivity
    exact mul_nonneg (mul_nonneg hτ hK) (by linarith)
  have hbd : ∀ y,(1/2)*bil (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) y y ≤ bil (Ss t) y y ∧
      bil (Ss t) y y ≤ (3/2)*bil (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) y y := fun y => by
    rw [bil_one_wsum]; constructor <;> linarith [(h2 y).1,(h2 y).2]
  have hleg : ∀ y,bil ((n:ℝ) • ((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀᵀ*Ss t+
      Ss t*(energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)-S') y y ≤
      bil (τ • symRD ν T1 S c d fE fO t+a • (depthFace (σ/2)*depthFace (σ/2))+s • 1-(n:ℝ) • faceGamma) y y := by
    intro y; rw [depthFace_sq]; exact h4 y
  obtain ⟨k1,k2,k3⟩ := tensor_corr h3 hKd h1 hbd (by exact_mod_cast hn) hKb hKn _ _ _ _ (depthFace_symm (σ/2)) (faceGamma_psd hn) ha hsn hleg Z
  refine ⟨k1,?_,?_⟩
  swap
  · simpa only [inner_faceGamma hn] using k3
  refine k2.trans ?_
  -- the face weight by le:dir-face (third bound)
  have th : ∀ r,‖legOp (depthFace (n:=n) (M:=M) (σ/2)) r Z‖^2 ≤ Cf*(∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2+
      ‖legOp (depthFace (n:=n) (M:=M) b) r (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z)‖^2) :=
    fun r => third n M hε hs c0 hn2 hv r Z
  have hG := k3
  simp only [inner_faceGamma hn] at hG
  set G := ∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2
  set W := ∑ r,wLeg Sn r faceGamma Z
  set F := ∑ r,‖legOp (depthFace (n:=n) (M:=M) b) r (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z)‖^2
  have sF : ∑ r,‖legOp (depthFace (n:=n) (M:=M) (σ/2)) r Z‖^2 ≤ Cf*j*G+Cf*F := by
    calc _ ≤ ∑ r,Cf*(G+‖legOp (depthFace (n:=n) (M:=M) b) r (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z)‖^2) :=
          sum_le_sum fun r _ => th r
      _=_ := by rw [sum_congr rfl fun r _ => mul_add Cf G _,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
          nsmul_eq_mul,← mul_sum]; ring
  have hGW : G ≤ 4^(j-1)*W := by
    have e : (4:ℝ)^(j-1)*(1/4)^(j-1)=1 := by rw [← mul_pow]; norm_num
    have := mul_le_mul_of_nonneg_left hG (by positivity : (0:ℝ) ≤ 4^(j-1))
    rw [← mul_assoc,e,one_mul] at this; exact this
  have P0 : (0:ℝ) ≤ (7/4)^(j-1) := by positivity
  have aP := mul_nonneg ha P0
  have m1 := mul_le_mul_of_nonneg_left sF aP
  have m2 := mul_le_mul_of_nonneg_left hGW (mul_nonneg (mul_nonneg aP hCf) (Nat.cast_nonneg j))
  nlinarith

end SlabHeat3D
