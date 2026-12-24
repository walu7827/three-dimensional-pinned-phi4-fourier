import SlabHeat3D.M4DirTransY
import SlabHeat3D.M4FaceThird

/-!
# M4: le:dir-transport on tensors, the right side split by legs

directional.tex, le:dir-transport. With `W_r(X)=⟨S_{≠r}X_r⟩_Z`, which is linear in `X`, the one-leg right
side `Y=R_0+a D^2+sI-cG` gives
`c(⟨𝒮𝖢Z,Z⟩+⟨𝒮Z,𝖢Z⟩)-∂_t⟨𝒮Z,Z⟩≤∑W_r(R_0)+a(3/2)^{j-1}∑‖D_rZ‖^2+s(3/2)^{j-1}j‖Z‖^2-c∑W_r(G)`
when `I/2≤S≤3I/2`, and `∑W_r(G)≥2^{1-j}∑⟨G_r⟩_Z` for `G≥0`.
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor EulerSum

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

/-- `W_r(X)=⟨S_{≠r}X_r⟩_Z`. -/
noncomputable def wLeg (S : Matrix J J ℝ) (r : Fin j) (X : Matrix J J ℝ) (Z : Ten J j) : ℝ :=
  inner ℝ (prodOp (update (fun _ => S) r 1) (legOp X r Z)) Z

theorem wLeg_add (S : Matrix J J ℝ) (r : Fin j) (X Y : Matrix J J ℝ) (Z : Ten J j) :
    wLeg S r (X+Y) Z=wLeg S r X Z+wLeg S r Y Z := by
  unfold wLeg; rw [legOp_add,ContinuousLinearMap.add_apply,map_add,inner_add_left]

theorem wLeg_smul (S : Matrix J J ℝ) (r : Fin j) (c : ℝ) (X : Matrix J J ℝ) (Z : Ten J j) :
    wLeg S r (c • X) Z=c*wLeg S r X Z := by
  unfold wLeg; rw [legOp_smul,ContinuousLinearMap.smul_apply,map_smul,real_inner_smul_left]

theorem wLeg_sub (S : Matrix J J ℝ) (r : Fin j) (X Y : Matrix J J ℝ) (Z : Ten J j) :
    wLeg S r (X-Y) Z=wLeg S r X Z-wLeg S r Y Z := by
  unfold wLeg; rw [legOp_sub,ContinuousLinearMap.sub_apply,map_sub,inner_sub_left]

theorem inner_legOp_sq {D : Matrix J J ℝ} (hD : Dᵀ=D) (r : Fin j) (Z : Ten J j) :
    inner ℝ (legOp (D*D) r Z) Z=‖legOp D r Z‖^2 := by
  rw [← legOp_mul,ContinuousLinearMap.comp_apply,inner_legOp,hD,real_inner_self_eq_norm_sq]

theorem psd_mulSelf {D : Matrix J J ℝ} (hD : Dᵀ=D) : (D*D).PosSemidef := by
  have := posSemidef_conjTranspose_mul_self D
  rwa [conjTranspose_eq_transpose_of_trivial,hD] at this

theorem bil_one_nonneg (y : J → ℝ) : 0 ≤ bil (1 : Matrix J J ℝ) y y := by
  have := (PosSemidef.one (n:=J) (R:=ℝ))
  have h := (posSemidef_iff_dotProduct_mulVec.mp this).2 y
  rw [bil_dot]; simpa using h

/-- **The right side of le:dir-transport split by legs**, abstract form. -/
theorem tensor_absorb {S : ℝ → Matrix J J ℝ} {S' : Matrix J J ℝ} {t : ℝ} (hS : EDeriv S S' t)
    (hsym : (S t)ᵀ=S t)
    (hb : ∀ y,(1/2)*bil (1 : Matrix J J ℝ) y y ≤ bil (S t) y y ∧ bil (S t) y y ≤ (3/2)*bil (1 : Matrix J J ℝ) y y)
    (B R0 D G : Matrix J J ℝ) (hD : Dᵀ=D) (hG : G.PosSemidef) {a s c : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hleg : ∀ y,bil (c • (Bᵀ*S t+S t*B)-S') y y ≤ bil (R0+a • (D*D)+s • 1-c • G) y y) (Z : Ten J j) :
    HasDerivAt (fun t => inner ℝ (prodOp (fun _ => S t) Z) Z) (∑ r,wLeg (S t) r S' Z) t ∧
    c*(inner ℝ (prodOp (fun _ => S t) (cSum B Z)) Z+inner ℝ (prodOp (fun _ => S t) Z) (cSum B Z))-
      ∑ r,wLeg (S t) r S' Z ≤
      ∑ r,wLeg (S t) r R0 Z+a*(3/2)^(j-1)*∑ r,‖legOp D r Z‖^2+s*(3/2)^(j-1)*(j*‖Z‖^2)-
        c*∑ r,wLeg (S t) r G Z ∧
    (1/2)^(j-1)*∑ r,inner ℝ (legOp G r Z) Z ≤ ∑ r,wLeg (S t) r G Z := by
  have hpos : ∀ y,0 ≤ bil (S t) y y := fun y => le_trans (by have := bil_one_nonneg y; linarith) (hb y).1
  obtain ⟨h1,h2⟩ := tensor_step hS hsym hpos B _ c hleg Z
  have hSp : (S t).PosSemidef := psd_of_bil hsym hpos
  have hup : ((3/2:ℝ) • (1 : Matrix J J ℝ)-S t).PosSemidef := by
    refine psd_of_bil (by rw [transpose_sub,transpose_smul,transpose_one,hsym]) fun y => ?_
    rw [bil_sub,bil_smul]; linarith [(hb y).2]
  have hlo : (S t-(1/2:ℝ) • (1 : Matrix J J ℝ)).PosSemidef := by
    refine psd_of_bil (by rw [transpose_sub,transpose_smul,transpose_one,hsym]) fun y => ?_
    rw [bil_sub,bil_smul]; linarith [(hb y).1]
  have cmp := fun (P : Matrix J J ℝ) (hP : P.PosSemidef) (r : Fin j) =>
    weight_compare (by norm_num : (0:ℝ) ≤ 1/2) hSp hup hlo hP r Z
  refine ⟨h1,?_,?_⟩
  · refine h2.trans ?_
    have e : ∀ r,inner ℝ (prodOp (update (fun _ => S t) r 1) (legOp (R0+a • (D*D)+s • 1-c • G) r Z)) Z=
        wLeg (S t) r R0 Z+a*wLeg (S t) r (D*D) Z+s*wLeg (S t) r 1 Z-c*wLeg (S t) r G Z := fun r => by
      change wLeg (S t) r _ Z=_
      rw [wLeg_sub,wLeg_add,wLeg_add,wLeg_smul,wLeg_smul,wLeg_smul]
    simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum]
    have fD : ∑ r,wLeg (S t) r (D*D) Z ≤ (3/2)^(j-1)*∑ r,‖legOp D r Z‖^2 := by
      rw [mul_sum]; refine sum_le_sum fun r _ => ?_
      have := (cmp _ (psd_mulSelf hD) r).2
      rw [inner_legOp_sq hD] at this; exact this
    have f1 : ∑ r,wLeg (S t) r 1 Z ≤ (3/2)^(j-1)*(j*‖Z‖^2) := by
      have : ∀ r : Fin j,wLeg (S t) r 1 Z ≤ (3/2)^(j-1)*‖Z‖^2 := fun r => by
        have := (cmp _ PosSemidef.one r).2
        unfold wLeg; rw [legOp_one,ContinuousLinearMap.one_apply]
        rwa [legOp_one,ContinuousLinearMap.one_apply,real_inner_self_eq_norm_sq] at this
      calc _ ≤ ∑ _r : Fin j,(3/2:ℝ)^(j-1)*‖Z‖^2 := sum_le_sum fun r _ => this r
        _=_ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
    have := mul_le_mul_of_nonneg_left fD ha
    have := mul_le_mul_of_nonneg_left f1 hs
    linarith
  · rw [mul_sum]; exact sum_le_sum fun r _ => (cmp G hG r).1

theorem depthFace_sq {n M : ℕ} [NeZero M] (σ : ℝ) :
    depthFace (n:=n) (M:=M) (σ/2)*depthFace (σ/2)=wdiag (faceWt σ) := by
  unfold depthFace wdiag
  rw [diagonal_mul_diagonal]; congr 1; funext z
  rw [← Real.exp_add]
  rcases z with l|l <;> (simp only [Sum.elim_inl,Sum.elim_inr,faceWt,jSite]; congr 1; change _=-σ*(endDepth l.1:ℝ); simp only [id]; ring)

theorem depthFace_symm {n M : ℕ} [NeZero M] (κ : ℝ) : (depthFace (n:=n) (M:=M) κ)ᵀ=depthFace κ := by
  unfold depthFace; exact diagonal_transpose _

theorem faceGamma_psd {n M : ℕ} [NeZero M] (hn : 0<n) : (faceGamma (n:=n) (M:=M)).PosSemidef := by
  have := posSemidef_conjTranspose_mul_self (faceGamma (n:=n) (M:=M))
  rwa [conjTranspose_eq_transpose_of_trivial,faceGamma_symm,faceGamma_idem hn] at this

theorem bil_one_wsum {n M : ℕ} [NeZero M] (y : SlabCoord (Site n M) → ℝ) :
    bil (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) y y=wsum (fun _ => 1) y := by
  rw [wsum_bil]; congr 1; unfold wdiag
  rw [← diagonal_one]; congr 1; funext a; rcases a with a|a <;> rfl

variable {ι : Type}

set_option maxHeartbeats 4000000 in
/-- **le:dir-transport** (directional.tex): on tensors, with `S_{≠r}` on the other legs,
`n(⟨𝒮𝖢Z,Z⟩+⟨𝒮Z,𝖢Z⟩)-∂_t⟨𝒮Z,Z⟩≤∑⟨S_{≠r}τ[v∂_xb-∂_tb]_r⟩-(n-aC_fj3^{j-1})∑⟨S_{≠r}Γ_r⟩
+a(3/2)^{j-1}C_f∑‖(D_b)_r𝖢Z‖^2+s(3/2)^{j-1}j‖Z‖^2`, with `a=τK(nε+1+1/δ)` and
`s=τK(1/n+ε+δ+ε^2/δ+nε^3)`; the face weight is paid by le:dir-face (third bound). -/
theorem dir_transport_ten {ν : ℝ} (hν : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he00 : 0 ≤ e0) (S : Finset ι) {T1 : ℝ}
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
    ∀ {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j),
    HasDerivAt (fun t => inner ℝ (prodOp (fun _ => Ss t) Z) Z) (∑ r,wLeg (Ss t) r S' Z) t ∧
    (n:ℝ)*(inner ℝ (prodOp (fun _ => Ss t) (cSum B Z)) Z+inner ℝ (prodOp (fun _ => Ss t) Z) (cSum B Z))-
      ∑ r,wLeg (Ss t) r S' Z ≤
      ∑ r,wLeg (Ss t) r (τ • symRD ν T1 S c d fE fO t) Z-
        (n-a*(3/2)^(j-1)*Cf*j*2^(j-1))*∑ r,wLeg (Ss t) r faceGamma Z+
        a*(3/2)^(j-1)*Cf*∑ r,‖legOp (depthFace (n:=n) (M:=M) b) r (cSum B Z)‖^2+s*(3/2)^(j-1)*(j*‖Z‖^2) ∧
    (1/2)^(j-1)*∑ r,‖legOp (faceGamma (n:=n) (M:=M)) r Z‖^2 ≤ ∑ r,wLeg (Ss t) r faceGamma Z := by
  obtain ⟨σ,K,Cn,hσ,hK,hCn,dy⟩ := dir_transport_y hν he0 he00 S T0 hc A R
  obtain ⟨b,hb,η₀,hη₀,Cf,hCf,third⟩ := dir_face_third hν (κ:=σ/2) (by linarith)
  refine ⟨K,Cn,b,η₀,Cf,hK,hCn,hb,hη₀,hCf,fun {δb} hδb => ?_⟩
  obtain ⟨τ1,KH,hτ1,hKH,dy2⟩ := dy hδb
  refine ⟨τ1,KH,hτ1,hKH,fun {τ} hτ hτ1' {δ} hδ n M _ ε hε hs heε hR hn2 c0 hv fE fO hf => ?_⟩
  obtain ⟨Hb,hHb,hHo,hHf,hHs,dy3⟩ := dy2 hτ hτ1' hδ n M ε hε hs heε hR hf
  refine ⟨Hb,hHb,hHo,hHf,hHs,?_⟩
  intro Sw Ss t ht hT S' a s j Z
  obtain ⟨h1,h2,h3,h4⟩ := dy3 t ht hT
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
  obtain ⟨k1,k2,k3⟩ := tensor_absorb h3 h1 hbd _ _ _ _ (depthFace_symm (σ/2)) (faceGamma_psd hn) ha hsn hleg Z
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
  set W := ∑ r,wLeg (Ss t) r faceGamma Z
  set F := ∑ r,‖legOp (depthFace (n:=n) (M:=M) b) r (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z)‖^2
  have sF : ∑ r,‖legOp (depthFace (n:=n) (M:=M) (σ/2)) r Z‖^2 ≤ Cf*j*G+Cf*F := by
    calc _ ≤ ∑ r,Cf*(G+‖legOp (depthFace (n:=n) (M:=M) b) r (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z)‖^2) :=
          sum_le_sum fun r _ => th r
      _=_ := by rw [sum_congr rfl fun r _ => mul_add Cf G _,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
          nsmul_eq_mul,← mul_sum]; ring
  have hGW : G ≤ 2^(j-1)*W := by
    have e : (2:ℝ)^(j-1)*(1/2)^(j-1)=1 := by rw [← mul_pow]; norm_num
    have := mul_le_mul_of_nonneg_left hG (by positivity : (0:ℝ) ≤ 2^(j-1))
    rw [← mul_assoc,e,one_mul] at this; exact this
  have P0 : (0:ℝ) ≤ (3/2)^(j-1) := by positivity
  have aP := mul_nonneg ha P0
  have m1 := mul_le_mul_of_nonneg_left sF aP
  have m2 := mul_le_mul_of_nonneg_left hGW (mul_nonneg (mul_nonneg aP hCf) (Nat.cast_nonneg j))
  nlinarith

end SlabHeat3D
