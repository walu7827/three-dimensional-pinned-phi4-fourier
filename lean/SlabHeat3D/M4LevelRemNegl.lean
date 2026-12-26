import SlabHeat3D.M4NewErrSNegl
import SlabHeat3D.M4LayerNegl
import SlabHeat3D.M4DirRiseSlab

/-!
# M4: the remainder of the level inequality is negligible

The remainder of `level_slab` (besides the window terms `2(E_r+E_{sw})`) at level `i`, `j=2i+4`, is
`(τK(nε+1+1/δ)c^{j-1}C_f+D_0c^{j-1})\sum_h‖(D_b)_h𝖢_jZ‖^2+2b_0(c^j‖Z‖ρ+je\,c^{j-1}‖Z‖‖𝒫Z‖)`
`+2b_0j\cdot jc^{j-1}e‖6C_m‖‖Z‖^2+j\cdot jc^{j-1}eK_X‖Z‖^2` with `c=7/4`, `e=κ_e/n`. With
`‖Z‖\le F`, `\sqrt n‖𝖢_jZ‖\le G`, `ρ`, `‖𝒫Z‖\le P`, `‖C_m‖\le K_C` it is at most `levelRemB`
(`level_rem_le`; the face sum by `depthFace_contract`). Along slab sequences `levelRemB` is
`ε\cdot`coarse `+n^{-1}\cdot`coarse `+ρ\cdot`coarse (`levelRemB_eq`), hence negligible when `ρ` is
(`negl_levelRemB`); the factors `c^j` multiply only these `n`-small terms.
-/

namespace SlabHeat3D
open Filter Topology Finset Matrix Tensor EulerSum
open scoped Matrix.Norms.L2Operator

/-- The bound of the remainder of `level_slab` at level `i`. -/
noncomputable def levelRemB (i : ℕ) (n τ K nε δ Cf D0 b0 κe KC KX F Fc ρ P : ℝ) : ℝ :=
  (τ*K*(nε+1+1/δ)*(7/4:ℝ)^(2*i+3)*Cf+D0*(7/4:ℝ)^(2*i+3))*(((2*i+4:ℕ):ℝ)*Fc^2)+
    2*b0*((7/4:ℝ)^(2*i+4)*F*ρ+((2*i+4:ℕ):ℝ)*(κe/n)*(7/4:ℝ)^(2*i+3)*F*P)+
    2*b0*(((2*i+4:ℕ):ℝ)*(((2*i+4:ℕ):ℝ)*(7/4:ℝ)^(2*i+3)*(κe/n)*(6*KC)*F^2))+
    ((2*i+4:ℕ):ℝ)*(((2*i+4:ℕ):ℝ)*(7/4:ℝ)^(2*i+3)*(κe/n)*KX*F^2)

section
variable {n M : ℕ} [NeZero M]

theorem face_sum_le {j : ℕ} {b : ℝ} (hb : 0 ≤ b) (V : Ten (SlabCoord (Site n M)) j) :
    ∑ h,‖legOp (depthFace (n:=n) (M:=M) b) h V‖^2 ≤ j*‖V‖^2 := by
  calc ∑ h,‖legOp (depthFace (n:=n) (M:=M) b) h V‖^2 ≤ ∑ _h : Fin j,‖V‖^2 :=
        sum_le_sum fun h _ => pow_le_pow_left₀ (norm_nonneg _) (depthFace_contract hb h V) 2
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- **The remainder of `level_slab` is at most `levelRemB`.** -/
theorem level_rem_le (i : ℕ) {B Cm : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (Z Pz : Ten (SlabCoord (Site n M)) (2*i+4))
    {τ K nε δ Cf D0 b0 κe KC KX F Fc ρ ρ0 P bF : ℝ} (hτ : 0 ≤ τ) (hK : 0 ≤ K) (hnε : 0 ≤ nε) (hδ : 0 < δ)
    (hCf : 0 ≤ Cf) (hD0 : 0 ≤ D0) (hb0 : 0 ≤ b0) (hκe : 0 ≤ κe) (hn : 0 ≤ (n:ℝ)) (hKX : 0 ≤ KX) (hbF : 0 ≤ bF)
    (hF : ‖Z‖ ≤ F) (hFc : ‖cSum B Z‖ ≤ Fc) (hρ0 : 0 ≤ ρ0) (hρ : ρ0 ≤ ρ) (hP : ‖Pz‖ ≤ P) (hC : ‖Cm‖ ≤ KC) :
    (τ*K*(nε+1+1/δ)*(7/4:ℝ)^(2*i+4-1)*Cf+D0*(7/4:ℝ)^(2*i+4-1))*
        (∑ h,‖legOp (depthFace (n:=n) (M:=M) bF) h (cSum B Z)‖^2)+
      2*b0*((7/4:ℝ)^(2*i+4) * ‖Z‖ * ρ0+(2*i+4:ℕ)*(κe/n)*(7/4:ℝ)^(2*i+4-1) * ‖Z‖ * ‖Pz‖)+
      2*b0*((2*i+4:ℕ)*((2*i+4:ℕ)*(7/4:ℝ)^(2*i+4-1)*(κe/n) * ‖(6:ℝ) • Cm‖ * ‖Z‖^2))+
      (2*i+4:ℕ)*((2*i+4:ℕ)*(7/4:ℝ)^(2*i+4-1)*(κe/n)*KX * ‖Z‖^2) ≤
    levelRemB i n τ K nε δ Cf D0 b0 κe KC KX F Fc ρ P := by
  have e1 : 2*i+4-1=2*i+3 := by omega
  rw [e1]
  unfold levelRemB
  have hZ := norm_nonneg Z
  have hF0 : 0 ≤ F := hZ.trans hF
  have hj : (0:ℝ) ≤ ((2*i+4:ℕ):ℝ) := Nat.cast_nonneg _
  have hc : (0:ℝ) ≤ (7/4:ℝ)^(2*i+3) := by positivity
  have hc4 : (0:ℝ) ≤ (7/4:ℝ)^(2*i+4) := by positivity
  have he : 0 ≤ κe/n := div_nonneg hκe hn
  have hcoef : 0 ≤ τ*K*(nε+1+1/δ)*(7/4:ℝ)^(2*i+3)*Cf+D0*(7/4:ℝ)^(2*i+3) := by positivity
  have t1 := mul_le_mul_of_nonneg_left ((face_sum_le hbF (cSum B Z)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hFc 2) hj)) hcoef
  have hC6 : ‖(6:ℝ) • Cm‖ ≤ 6*KC := by rw [norm_smul]; norm_num; linarith
  have hZ2 : ‖Z‖^2 ≤ F^2 := pow_le_pow_left₀ hZ hF 2
  have t2 : (7/4:ℝ)^(2*i+4)*‖Z‖*ρ0+((2*i+4:ℕ):ℝ)*(κe/n)*(7/4:ℝ)^(2*i+3)*‖Z‖*‖Pz‖ ≤
      (7/4:ℝ)^(2*i+4)*F*ρ+((2*i+4:ℕ):ℝ)*(κe/n)*(7/4:ℝ)^(2*i+3)*F*P := by
    have a1 : (7/4:ℝ)^(2*i+4)*‖Z‖*ρ0 ≤ (7/4:ℝ)^(2*i+4)*F*ρ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hF hc4) hρ hρ0 (by positivity)
    have a2 : ((2*i+4:ℕ):ℝ)*(κe/n)*(7/4:ℝ)^(2*i+3)*‖Z‖*‖Pz‖ ≤ ((2*i+4:ℕ):ℝ)*(κe/n)*(7/4:ℝ)^(2*i+3)*F*P :=
      mul_le_mul (mul_le_mul_of_nonneg_left hF (by positivity)) hP (norm_nonneg _) (by positivity)
    linarith
  have t3 : ((2*i+4:ℕ):ℝ)*(((2*i+4:ℕ):ℝ)*(7/4:ℝ)^(2*i+3)*(κe/n)*‖(6:ℝ) • Cm‖*‖Z‖^2) ≤
      ((2*i+4:ℕ):ℝ)*(((2*i+4:ℕ):ℝ)*(7/4:ℝ)^(2*i+3)*(κe/n)*(6*KC)*F^2) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hC6 (by positivity)) hZ2
      (sq_nonneg _) ?_) hj
    have : 0 ≤ 6*KC := (norm_nonneg _).trans hC6
    positivity
  have t4 : ((2*i+4:ℕ):ℝ)*(((2*i+4:ℕ):ℝ)*(7/4:ℝ)^(2*i+3)*(κe/n)*KX*‖Z‖^2) ≤
      ((2*i+4:ℕ):ℝ)*(((2*i+4:ℕ):ℝ)*(7/4:ℝ)^(2*i+3)*(κe/n)*KX*F^2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ2 (by positivity)) hj
  have u2 := mul_le_mul_of_nonneg_left t2 (by linarith : (0:ℝ) ≤ 2*b0)
  have u3 := mul_le_mul_of_nonneg_left t3 (by linarith : (0:ℝ) ≤ 2*b0)
  push_cast at t1 u2 u3 t4 ⊢
  linarith

end

variable {nS : ℕ → ℕ}

/-- **`levelRemB` is negligible along slab sequences.** -/
theorem negl_levelRemB (hn : Tendsto nS atTop atTop) (iS : ℕ → ℕ) {A : ℝ}
    (hk : ∀ᶠ k in atTop,(iS k:ℝ)+4 ≤ A*((mStar (nS k):ℝ)+1))
    {τ K δ Cf D0 b0 κe KC KX ℓ1 : ℝ} {εS FS GS ρS PS : ℕ → ℝ} (hℓ : 0 ≤ ℓ1) (hε0 : ∀ k,0 ≤ εS k)
    (hnε : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1) (hF : Coarse nS FS) (hG : Coarse nS GS) (hP : Coarse nS PS)
    (hρ : Negl nS ρS) :
    Negl nS (fun k => levelRemB (iS k) (nS k) τ K ((nS k:ℝ)*εS k) δ Cf D0 b0 κe KC KX (FS k)
      (GS k/Real.sqrt (nS k)) (ρS k) (PS k)) := by
  set c3 := fun k => (7/4:ℝ)^(2*iS k+3)
  set c4 := fun k => (7/4:ℝ)^(2*iS k+4)
  set jj := fun k => ((2*iS k+4:ℕ):ℝ)
  have hc3 : Coarse nS c3 := coarse_wpow hn iS (by norm_num) 3 hk
  have hc4 : Coarse nS c4 := coarse_wpow hn iS (by norm_num) 4 hk
  have hjj : Coarse nS jj := by
    refine (coarse_wpow hn iS (σ:=2) (by norm_num) 4 hk).mono (Eventually.of_forall fun k => ?_)
    rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (by positivity)]
    simp only [jj]
    exact_mod_cast (Nat.lt_two_pow_self).le
  set X1 := fun k => τ*K*c3 k*Cf*(jj k*GS k^2)
  set X2 := fun k => (τ*K*(1+1/δ)*c3 k*Cf+D0*c3 k)*(jj k*GS k^2)+2*b0*(jj k*κe*c3 k*FS k*PS k)+
    2*b0*(jj k*(jj k*c3 k*κe*(6*KC)*FS k^2))+jj k*(jj k*c3 k*κe*KX*FS k^2)
  set X3 := fun k => 2*b0*(c4 k*FS k)
  have hX1 : Coarse nS X1 := ((((Coarse.const hn (τ*K)).mul hn hc3).mul hn (Coarse.const hn Cf)).mul hn
    (hjj.mul hn (hG.pow hn 2)))
  have hX2 : Coarse nS X2 := by
    have y1 : Coarse nS (fun k => (τ*K*(1+1/δ)*c3 k*Cf+D0*c3 k)*(jj k*GS k^2)) :=
      ((((Coarse.const hn (τ*K*(1+1/δ))).mul hn hc3).mul hn (Coarse.const hn Cf)).add hn
        ((Coarse.const hn D0).mul hn hc3)).mul hn (hjj.mul hn (hG.pow hn 2))
    have y2 : Coarse nS (fun k => 2*b0*(jj k*κe*c3 k*FS k*PS k)) :=
      (Coarse.const hn (2*b0)).mul hn ((((hjj.mul hn (Coarse.const hn κe)).mul hn hc3).mul hn hF).mul hn hP)
    have y3 : Coarse nS (fun k => 2*b0*(jj k*(jj k*c3 k*κe*(6*KC)*FS k^2))) :=
      (Coarse.const hn (2*b0)).mul hn (hjj.mul hn ((((hjj.mul hn hc3).mul hn (Coarse.const hn κe)).mul hn
        (Coarse.const hn (6*KC))).mul hn (hF.pow hn 2)))
    have y4 : Coarse nS (fun k => jj k*(jj k*c3 k*κe*KX*FS k^2)) :=
      hjj.mul hn ((((hjj.mul hn hc3).mul hn (Coarse.const hn κe)).mul hn (Coarse.const hn KX)).mul hn (hF.pow hn 2))
    exact ((y1.add hn y2).add hn y3).add hn y4
  have hX3 : Coarse nS X3 := (Coarse.const hn (2*b0)).mul hn (hc4.mul hn hF)
  have hinv : Negl nS (fun k => 1/(nS k:ℝ)) := by
    refine (negl_rpow (nS:=nS) 1 one_pos).mono ?_
    filter_upwards [npos_eventually hn] with k hk
    have h0 : (0:ℝ) < nS k := by linarith
    rw [Real.rpow_neg_one,one_div]
  refine ((((negl_eps hn hℓ hnε).mul_coarse hn hX1).add hn (hinv.mul_coarse hn hX2)).add hn
    (hρ.mul_coarse hn hX3)).mono ?_
  filter_upwards [npos_eventually hn] with k hk
  have h0 : (0:ℝ) < nS k := by linarith
  refine le_of_eq (congrArg _ ?_)
  have hs : Real.sqrt (nS k)^2=nS k := Real.sq_sqrt h0.le
  have hs0 : Real.sqrt (nS k) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have hq : (GS k/Real.sqrt (nS k))^2=GS k^2/(nS k:ℝ) := by rw [div_pow,hs]
  unfold levelRemB
  rw [hq]
  simp only [X1,X2,X3,c3,c4,jj]
  field_simp
  ring

end SlabHeat3D
