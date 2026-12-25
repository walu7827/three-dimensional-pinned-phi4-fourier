import SlabHeat3D.M4DirMainP1
import SlabHeat3D.M4DirSymRD
import SlabHeat3D.M4DirFacePay

/-!
# M4, pr:dir-energy: the one-leg main operator split into the pieces of the energy

The main operator `mainQ` of (P1) (`main_P1`) is the transport readout plus `2b_0` times the
return minus the loss: `mainQ=τ\,\mathrm{symRD}+2b_0(\mathcal Q-Λ)` (`mainQ_split`), with
`\mathcal Q=6\sum_r[φ_{r_0}φ_{r_1}φ_{r_2}]\,J_{\lim}` the quantized three-leg return (le:dir-return,
second line, eq:dir-J) and `Λ=[λa]` the quantized loss (first line). These are the matrices `X_1`, `Q`,
`Λ` of `dir_level_combine`, so its hypothesis `hP` is `main_P1`.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M] {ι : Type}

/-- The quantized three-leg return `\mathcal Q`. -/
def mainJ (ν τ : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (TE TO : ι → SlabWave → ℝ) (t : ℝ) :
    Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
  (6:ℝ) • ∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),
      quantSymC (ι:=Unit) (fun _ : Unit => fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)
        (fun _ s k => jLim ν (fun l => gW ν S TE TO (r l)) s k)

/-- The quantized loss `Λ=[λa]`. -/
def mainL (ν τ : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (TE TO : ι → SlabWave → ℝ) (t : ℝ) :
    Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
  quantSymC (Sum.elim (fun _ : Unit => fun _ => (1:ℝ)) (gB S c d t))
      (fun q s k => Sum.elim (fun _ : Unit => fun _ _ => (1:ℝ)) (fun q s k => τ*aB ν S TE TO q s k) q s k*loss208 ν k)

/-- **`mainQ=τ\,\mathrm{symRD}+2b_0(\mathcal Q-Λ)`.** -/
theorem mainQ_split (ν τ b' T1 : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) {fE fO : ι → ℤ → Face M → ℝ}
    {TE TO : ι → SlabWave → ℝ} (hTE : ∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=TE i (gwv k))
    (hTO : ∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*TO i (gwv k)) (t : ℝ) :
    mainQ (n:=n) (M:=M) ν τ b' T1 S c d TE TO t=
      τ • symRD ν T1 S c d fE fO t+(2*b') • (mainJ ν τ S c d TE TO t-mainL ν τ S c d TE TO t) := by
  rw [symRD_quant ν T1 S c d hTE hTO t]
  rfl


/-- **The first line in the form `hF` of `dir_level_combine`**: the first line of le:dir-return
is read with the weight `\mathcal S_s` and the periodic kernel `D_T` (`ret_weight_ten`); changing
`D_T` to the insertion `\mathcal P` (`gr_shift_second`) and `\mathcal S_s` to `\mathcal S_n`
costs `‖\mathcal S_sZ‖A_2+A_3‖\mathcal PZ‖`. -/
theorem first_line_hF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (SnZ SsZ DZ PZ : E) {L A1 A2 A3 : ℝ}
    (h1 : |inner ℝ SsZ DZ+L| ≤ A1) (h2 : ‖PZ-DZ‖ ≤ A2) (h3 : ‖SnZ-SsZ‖ ≤ A3) :
    |inner ℝ SnZ PZ+L| ≤ A1+‖SsZ‖*A2+A3*‖PZ‖ := by
  have e : inner ℝ SnZ PZ+L=(inner ℝ SsZ DZ+L)+inner ℝ SsZ (PZ-DZ)+inner ℝ (SnZ-SsZ) PZ := by
    rw [inner_sub_right,inner_sub_left]; ring
  rw [e]
  have k2 := (abs_real_inner_le_norm SsZ (PZ-DZ)).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  have k3 := (abs_real_inner_le_norm (SnZ-SsZ) PZ).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  linarith


/-- The readings `⟨Y_h,(\cdot)_hY_h⟩` of `ret2_concrete` as one-leg weighted readings: with
`W_h(X)=⟨Y_h,X_hY_h⟩`, the main term `6\sum_h(\sum_r⟨q_r\rangle_{Y_h}+⟨C\rangle_{Y_h})` is
`\sum_h(W_h(6\sum_rq_r)+W_h(6C))`. -/
theorem ret2_readW {j : ℕ} {S : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (Z : Ten (SlabCoord (Site n M)) j) (Y : Fin j → Ten (SlabCoord (Site n M)) j)
    (hY : ∀ h W,wLeg S h W Z=inner ℝ (Y h) (legOp W h (Y h))) {κ : Type} [Fintype κ]
    (q : κ → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (Cm : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    6*∑ h,(∑ r,inner ℝ (legOp (q r) h (Y h)) (Y h)+inner ℝ (Y h) (legOp Cm h (Y h)))=
      ∑ h,(wLeg S h ((6:ℝ) • ∑ r,q r) Z+wLeg S h ((6:ℝ) • Cm) Z) := by
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [hY,hY,legOp_smul,legOp_smul,legOp_sum]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.coe_sum',Finset.sum_apply,inner_smul_right,
    inner_sum,real_inner_comm (Y h)]
  ring

/-- **The second line in the form `hS` of `dir_level_combine`**: the rise work is
`b_0⟨Z,GZ⟩` up to `E` (`rise_weighted`), and `⟨GZ,Z⟩` is the weighted reading of
`\mathcal Q` and of the commutator `C_m` up to `E'` (`ret2_concrete` with `ret2_readW`). -/
theorem second_line_hS {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : E →L[ℝ] E) (x : E)
    {Rise b0 Er E' MQ MC : ℝ} (hb0 : 0 ≤ b0) (h1 : Rise ≤ b0*inner ℝ x (G x)+Er)
    (h2 : |inner ℝ (G x) x-(MQ+MC)| ≤ E') : Rise ≤ b0*(MQ+MC)+(b0*E'+Er) := by
  rw [real_inner_comm] at h1
  have := (abs_le.mp h2).2
  nlinarith


/-- **One-leg bilinear bounds lift to the weighted readings**: if `y^TXy\le y^TPy` for every `y`, then
`W_h(X)\le W_h(P)` for a PSD weight (on `Y_h=S_{\ne h}^{1/2}Z`, fibre by fibre). This lifts the
one-leg bound `corr_leg` to `hK` of `dir_level_combine`. -/
theorem wLeg_mono_bil {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ} {S X P : Matrix J J ℝ} (hS : S.PosSemidef)
    (hXP : ∀ y,bil X y y ≤ bil P y y) (h : Fin j) (Z : Ten J j) : wLeg S h X Z ≤ wLeg S h P Z := by
  obtain ⟨Y,hY,-⟩ := wLeg_factor hS h Z
  rw [hY,hY,real_inner_comm (legOp X h Y) Y,real_inner_comm (legOp P h Y) Y,inner_legOp_fibre,inner_legOp_fibre]
  exact sum_le_sum fun ρ _ => hXP _


/-- **`corr_leg` on the tensor**: its one-leg right side is the quadratic form of
`P=c_1(ζ+C E_R)+k((δ+a/δ)+(b/δ)w_s)`, so `\sum_hW_h(X)\le\sum_hW_h(P)`. -/
theorem corr_tensor {j : ℕ} {S X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hS : S.PosSemidef)
    {c1 ζ C k δ a b sw : ℝ} (R : ℕ)
    (hX : ∀ y,bil X y y ≤ c1*(ζ*∑ x,y x^2+C*bil (faceBand R) y y)+
      k*(δ*wsum (fun _ => 1) y+δ⁻¹*(a*wsum (fun _ => 1) y+b*wsum (fun x => Real.exp (-sw*faceDepth x)) y)))
    (Z : Ten (SlabCoord (Site n M)) j) :
    ∑ h,wLeg S h X Z ≤ ∑ h,wLeg S h ((c1*ζ+k*(δ+δ⁻¹*a)) • (1 : Matrix _ _ ℝ)+(c1*C) • faceBand R+
      (k*δ⁻¹*b) • wdiag (faceWt sw)) Z := by
  refine sum_le_sum fun h _ => wLeg_mono_bil hS (fun y => ?_) h Z
  rw [bil_add,bil_add,bil_smul,bil_smul,bil_smul,bil_one_sq,← wsum_bil]
  have e1 : wsum (fun _ => (1:ℝ)) y=∑ x,y x^2 := by rw [← bil_one_wsum,bil_one_sq]
  have e2 : wsum (fun x => Real.exp (-sw*faceDepth x)) y=wsum (faceWt sw) y := rfl
  have := hX y
  rw [e1,e2] at this
  linarith


/-- **`Y=P^{1/2}Z` for a general PSD product on the other legs**: for PSD `T_h`,
`⟨\prod_{h\ne r}T_h\,W_rZ,Z⟩=⟨Y,W_rY⟩` for every one-leg `W`. -/
theorem prod_factor {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ} {T : Fin j → Matrix J J ℝ}
    (hT : ∀ h,(T h).PosSemidef) (r : Fin j) (Z : Ten J j) :
    ∃ Y : Ten J j,∀ W : Matrix J J ℝ,inner ℝ (prodOp (Function.update T r W) Z) Z=inner ℝ Y (legOp W r Y) := by
  choose F hF using fun h => psd_factor (hT h)
  set T' := Function.update F r 1
  have hS' : Function.update T r 1=fun h => (T' h)ᵀ*T' h := by
    funext h
    by_cases hh : h=r
    · subst hh; simp [T']
    · simp only [T',Function.update_of_ne hh]; exact hF h
  refine ⟨prodOp T' Z,fun W => ?_⟩
  rw [prodOp_update_leg,ContinuousLinearMap.comp_apply,hS',← prodOp_comp (fun h => (T' h)ᵀ) T',
    ContinuousLinearMap.comp_apply]
  have hc := congrArg (fun F => F Z) (prodOp_comm_leg T' r (by simp [T']) W)
  simp only [ContinuousLinearMap.comp_apply] at hc
  rw [inner_prodOp]
  simp only [transpose_transpose]
  rw [hc,real_inner_comm]

/-- **One step of the endpoint comparison**: a one-leg lower bound `y^TSy\ge q|y|^2-y^TEy` gives
`⟨T_{k+1}⟩_Z\ge q⟨T_k⟩_Z-⟨\prod_{h\ne k}T_hE_k⟩_Z` along the chain `chainW`. -/
theorem chain_step {j : ℕ} {S E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hS : S.PosSemidef)
    {q : ℝ} (hq : ∀ y,q*bil (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) y y-bil E y y ≤ bil S y y)
    (k : ℕ) (hk : k < j) (Z : Ten (SlabCoord (Site n M)) j) :
    q*inner ℝ (prodOp (chainW S k) Z) Z-inner ℝ (prodOp (Function.update (chainW S k) ⟨k,hk⟩ E) Z) Z ≤
      inner ℝ (prodOp (chainW S (k+1)) Z) Z := by
  have hT : ∀ h,(chainW (j:=j) S k h).PosSemidef := fun h => by
    unfold chainW; split_ifs; exacts [hS,PosSemidef.one]
  obtain ⟨Y,hY⟩ := prod_factor hT ⟨k,hk⟩ Z
  have e1 : chainW (j:=j) S (k+1)=Function.update (chainW S k) ⟨k,hk⟩ S := by
    funext h
    by_cases hh : h=⟨k,hk⟩
    · subst hh; simp [chainW]
    · rw [Function.update_of_ne hh]; unfold chainW
      have : h.val ≠ k := fun e => hh (Fin.ext e)
      by_cases hl : h.val<k
      · simp [hl,show h.val<k+1 by omega]
      · simp [hl,show ¬ h.val<k+1 by omega]
  have e0 : chainW (j:=j) S k=Function.update (chainW S k) ⟨k,hk⟩ 1 := by
    funext h
    by_cases hh : h=⟨k,hk⟩
    · subst hh; simp [chainW]
    · rw [Function.update_of_ne hh]
  rw [e1]; conv_lhs => rw [e0]
  rw [hY,hY,Function.update_idem,hY,legOp_one,ContinuousLinearMap.one_apply]
  have key : ∀ X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,inner ℝ Y (legOp X ⟨k,hk⟩ Y)=∑ ρ,bil X (fibre ⟨k,hk⟩ Y ρ) (fibre ⟨k,hk⟩ Y ρ) := by
    intro X; rw [real_inner_comm,inner_legOp_fibre]; rfl
  have k1 := key 1
  rw [legOp_one,ContinuousLinearMap.one_apply] at k1
  rw [k1,key,key,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun ρ _ => hq _

/-- **One step of the endpoint comparison, upper form**: `y^TSy\le q|y|^2+y^TEy` gives
`⟨T_{k+1}⟩_Z\le q⟨T_k⟩_Z+⟨\prod_{h\ne k}T_hE_k⟩_Z` along the chain `chainW`. -/
theorem chain_step_up {j : ℕ} {S E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hS : S.PosSemidef)
    {q : ℝ} (hq : ∀ y,bil S y y ≤ q*bil (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) y y+bil E y y)
    (k : ℕ) (hk : k < j) (Z : Ten (SlabCoord (Site n M)) j) :
    inner ℝ (prodOp (chainW S (k+1)) Z) Z ≤
      q*inner ℝ (prodOp (chainW S k) Z) Z+inner ℝ (prodOp (Function.update (chainW S k) ⟨k,hk⟩ E) Z) Z := by
  have hT : ∀ h,(chainW (j:=j) S k h).PosSemidef := fun h => by
    unfold chainW; split_ifs; exacts [hS,PosSemidef.one]
  obtain ⟨Y,hY⟩ := prod_factor hT ⟨k,hk⟩ Z
  have e1 : chainW (j:=j) S (k+1)=Function.update (chainW S k) ⟨k,hk⟩ S := by
    funext h
    by_cases hh : h=⟨k,hk⟩
    · subst hh; simp [chainW]
    · rw [Function.update_of_ne hh]; unfold chainW
      have : h.val ≠ k := fun e => hh (Fin.ext e)
      by_cases hl : h.val<k
      · simp [hl,show h.val<k+1 by omega]
      · simp [hl,show ¬ h.val<k+1 by omega]
  have e0 : chainW (j:=j) S k=Function.update (chainW S k) ⟨k,hk⟩ 1 := by
    funext h
    by_cases hh : h=⟨k,hk⟩
    · subst hh; simp [chainW]
    · rw [Function.update_of_ne hh]
  rw [e1]; conv_rhs => rw [e0]
  rw [hY,hY,Function.update_idem,hY,legOp_one,ContinuousLinearMap.one_apply]
  have key : ∀ X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,inner ℝ Y (legOp X ⟨k,hk⟩ Y)=∑ ρ,bil X (fibre ⟨k,hk⟩ Y ρ) (fibre ⟨k,hk⟩ Y ρ) := by
    intro X; rw [real_inner_comm,inner_legOp_fibre]; rfl
  have k1 := key 1
  rw [legOp_one,ContinuousLinearMap.one_apply] at k1
  rw [k1,key,key,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun ρ _ => hq _

end
end SlabHeat3D
