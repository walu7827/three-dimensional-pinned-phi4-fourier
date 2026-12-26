import SlabHeat3D.M4IntervalEnergy
import SlabHeat3D.M4SwitchNegl

/-!
# M4: the error of the long return window is negligible

`winErr` (the extra error of `level_window`, return window `T\to T'`) is
`2(b_0(T'-T)(6j^2‖S_l-S_s‖c^{j-1}‖Z‖^2+retGK(‖S_s-S_l‖)‖Z‖^2)+θj^2κ_eσ^{j-1}‖Z‖^2)`.
With `‖S_l-S_s‖\le δ`, `‖Z‖\le F`, `0\le T\le T'` it is at most `winB` (`winErr_le`, `retGK_eq`).
Along slab sequences with `T'=U_*=n^{10^{-4}}`, `δ\le K/n` and `κ_e=κ/n`, `winB` is
`(U_*/n)\cdot`coarse `+n^{-1}\cdot`coarse (`negl_winB`); the factors `c^j,σ^j` multiply only these.
-/

namespace SlabHeat3D
open Filter Matrix
open scoped Matrix.Norms.L2Operator

/-- The bound of `winErr`. -/
noncomputable def winB (i : ℕ) (δ a σ c b0 T' θ κe F : ℝ) : ℝ :=
  2*(b0*(T'*(6*(((2*i+4:ℕ):ℝ)*(((2*i+4:ℕ):ℝ)*δ*c^(2*i+3)*F^2))+δ*retGK i a σ 1*F^2))+
    θ*((2*i+4:ℕ):ℝ)*(((2*i+4:ℕ):ℝ)*κe*σ^(2*i+3)*F*F))

theorem winErr_le {n M : ℕ} [NeZero M] (i : ℕ) (Sl Ss : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    {a σ c b0 T T' θ κe δ F : ℝ} (Z : Tensor.Ten (SlabCoord (Site n M)) (2*i+4)) (ha : 0 ≤ a) (hσ : 0 ≤ σ)
    (hc : 0 ≤ c) (hb0 : 0 ≤ b0) (hT : 0 ≤ T) (hTT : T ≤ T') (hθ : 0 ≤ θ) (hκ : 0 ≤ κe)
    (hδ : ‖Sl-Ss‖ ≤ δ) (hF : ‖Z‖ ≤ F) :
    winErr i Sl Ss a σ c b0 T T' θ κe Z ≤ winB i δ a σ c b0 T' θ κe F := by
  unfold winErr winB
  rw [show 2*i+4-1=2*i+3 by omega,retGK_eq,norm_sub_rev Ss Sl]
  have hZ := norm_nonneg Z
  have hZ2 : ‖Z‖^2 ≤ F^2 := pow_le_pow_left₀ hZ hF 2
  have hZZ : ‖Z‖*‖Z‖ ≤ F*F := mul_le_mul hF hF hZ (hZ.trans hF)
  have hS := norm_nonneg (Sl-Ss)
  have hδ0 : 0 ≤ δ := hS.trans hδ
  have hj : (0:ℝ) ≤ ((2*i+4:ℕ):ℝ) := Nat.cast_nonneg _
  have hcj : 0 ≤ c^(2*i+3) := pow_nonneg hc _
  have hσj : 0 ≤ σ^(2*i+3) := pow_nonneg hσ _
  have hR : 0 ≤ retGK i a σ 1 := by
    unfold retGK; have : 0 ≤ (max σ ((a^2*σ)^3))^(2*i+4-1) := pow_nonneg (le_max_of_le_left hσ) _
    positivity
  have t1 : (T'-T)*(6*(((2*i+4:ℕ):ℝ)*(((2*i+4:ℕ):ℝ)*‖Sl-Ss‖*c^(2*i+3)*‖Z‖^2))+‖Sl-Ss‖*retGK i a σ 1*‖Z‖^2) ≤
      T'*(6*(((2*i+4:ℕ):ℝ)*(((2*i+4:ℕ):ℝ)*δ*c^(2*i+3)*F^2))+δ*retGK i a σ 1*F^2) := by
    refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
    gcongr
  have t3 : θ*((2*i+4:ℕ):ℝ)*(((2*i+4:ℕ):ℝ)*κe*σ^(2*i+3)*‖Z‖*‖Z‖) ≤
      θ*((2*i+4:ℕ):ℝ)*(((2*i+4:ℕ):ℝ)*κe*σ^(2*i+3)*F*F) := by
    have e1 : ((2*i+4:ℕ):ℝ)*κe*σ^(2*i+3)*‖Z‖*‖Z‖=((2*i+4:ℕ):ℝ)*κe*σ^(2*i+3)*(‖Z‖*‖Z‖) := by ring
    have e2 : ((2*i+4:ℕ):ℝ)*κe*σ^(2*i+3)*F*F=((2*i+4:ℕ):ℝ)*κe*σ^(2*i+3)*(F*F) := by ring
    rw [e1,e2]; gcongr
  have u := mul_le_mul_of_nonneg_left t1 hb0
  have e3 : θ*((2*i+4:ℕ):ℝ)*(((2*i+4:ℕ):ℝ)*κe*σ^(2*i+3)*‖Z‖*‖Z‖)=θ*↑(2*i+4)*(↑(2*i+4)*κe*σ^(2*i+3)*‖Z‖*‖Z‖) := rfl
  push_cast at u t3 ⊢
  linarith

variable {nS : ℕ → ℕ}

/-- **`winB` is negligible along slab sequences.** -/
theorem negl_winB (hn : Tendsto nS atTop atTop) (iS : ℕ → ℕ) {A a σ c b0 θ κ : ℝ} (ha : 0 ≤ a)
    (hσ : 0 ≤ σ) (hc : 0 ≤ c) (hk : ∀ᶠ k in atTop,(iS k:ℝ)+4 ≤ A*((mStar (nS k):ℝ)+1))
    (hi : Coarse nS (fun k => (iS k:ℝ))) {KS FS : ℕ → ℝ} (hK : Coarse nS KS) (hF : Coarse nS FS) :
    Negl nS (fun k => winB (iS k) (KS k/nS k) a σ c b0 (EulerSum.Ustar (nS k)) θ (κ/nS k) (FS k)) := by
  set jj := fun k => ((2*iS k+4:ℕ):ℝ)
  have hjj : Coarse nS jj := ((hi.mul hn (Coarse.const hn 2)).add hn (Coarse.const hn 4)).mono
    (Eventually.of_forall fun k => le_of_eq (by simp only [jj]; push_cast; ring_nf))
  have hcw : Coarse nS (fun k => c^(2*iS k+3)) := coarse_wpow hn iS hc 3 hk
  have hσw : Coarse nS (fun k => σ^(2*iS k+3)) := coarse_wpow hn iS hσ 3 hk
  have hR := coarse_retGK1 hn iS ha hσ hk hi
  have hU : Negl nS (fun k => EulerSum.Ustar (nS k)/nS k) :=
    (negl_cut_inputs hn (fun _ => 0) (fun _ => 0) (Coarse.const hn 0) (fun _ => le_rfl)
      (fun _ => by simp)).2.2
  have hinv : Negl nS (fun k => 1/(nS k:ℝ)) := by
    refine (negl_rpow (nS:=nS) 1 one_pos).mono ?_
    filter_upwards [npos_eventually hn] with k hk
    rw [Real.rpow_neg_one,one_div]
  set X1 := fun k => 2*b0*(6*(jj k*(jj k*KS k*c^(2*iS k+3)*FS k^2))+KS k*retGK (iS k) a σ 1*FS k^2)
  set X2 := fun k => 2*θ*jj k*(jj k*κ*σ^(2*iS k+3)*FS k*FS k)
  have hX1 : Coarse nS X1 := (Coarse.const hn (2*b0)).mul hn (((Coarse.const hn 6).mul hn
    (hjj.mul hn ((((hjj.mul hn hK).mul hn hcw).mul hn (hF.pow hn 2))))).add hn ((hK.mul hn hR).mul hn (hF.pow hn 2)))
  have hX2 : Coarse nS X2 :=
    (((Coarse.const hn (2*θ)).mul hn hjj).mul hn (((((hjj.mul hn (Coarse.const hn κ)).mul hn hσw).mul hn hF).mul hn hF)))
  refine ((hU.mul_coarse hn hX1).add hn (hinv.mul_coarse hn hX2)).mono ?_
  filter_upwards [npos_eventually hn] with k hk
  have h0 : (0:ℝ) < nS k := by linarith
  refine le_of_eq (congrArg _ ?_)
  unfold winB
  simp only [X1,X2,jj]
  field_simp

end SlabHeat3D
