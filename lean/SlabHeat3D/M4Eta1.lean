import SlabHeat3D.M4TestRemNegl
import SlabHeat3D.M4WinErrNegl
import SlabHeat3D.M4EtaRise

/-!
# M4: the level errors of the interval step, input `hη1` of `interval_energy`

The left side of `hη1` has four parts: the level remainder `R_m` (`test_levels`), the long window
error `winErr` (`winErr_le`), the descent `2w_i(∑_lE_{d,i,l})‖Z_i‖` and the change of weight on the
rise (`rise_sw_le`). With `‖Z_i‖,‖Z_{i+1}‖\le F` it is at most `eta1B` (`eta1_le`), and along the
sequences, with each part negligible or coarse as in its lemma, `eta1B` is negligible (`negl_eta1`).
-/

namespace SlabHeat3D
open Matrix Finset Tensor Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The explicit bound of the left side of `hη1`. -/
def eta1B (ν : ℝ) (i n : ℕ) (ε R1 δW a σ c b0 T' θ κn F Ed : ℝ) : ℝ :=
  R1+winB i δW a σ c b0 T' θ κn F+2*(facW i*(Ed*F)+((2*(i+1)+4:ℕ):ℝ)*κn*σ^(2*(i+1)+4-1)*F*
    (abs (facW (i+1)/facW i)*(abs ((n:ℝ)*ε)*(raiseCost ν (2*i+3)*F))))

theorem one_le_facW (i : ℕ) : 1 ≤ facW i := by
  unfold facW; rw [show (1:ℝ)=Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))

variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

/-- **The level errors of the interval step** (pointwise). -/
theorem eta1_le (ν : ℝ) (i : ℕ) (ε : ℝ) (Sl Ss Sn : Matrix J J ℝ) (A : Matrix (Site n M) (Site n M) ℝ)
    {a σ c b0 T T' θ κn δW F R1 Rv Ed EdS : ℝ} (Zi : Ten J (2*i+4)) (Z1 : Ten J (2*(i+1)+4))
    (ha : 0 ≤ a) (hσ : 0 ≤ σ) (hc : 0 ≤ c) (hb0 : 0 ≤ b0) (hT : 0 ≤ T) (hTT : T ≤ T') (hθ : 0 ≤ θ) (hκ : 0 ≤ κn)
    (hδ : ‖Sl-Ss‖ ≤ δW) (hSn : ‖Sn-Ss‖ ≤ κn) (hZi : ‖Zi‖ ≤ F) (hZ1 : ‖Z1‖ ≤ F) (hR : Rv ≤ R1) (hEd0 : 0 ≤ EdS) (hEd : EdS ≤ Ed)
    (hL : ∀ x,‖riseL A (2*i+3) x‖ ≤ raiseCost ν (2*i+3)*‖x‖) (hRC : 0 ≤ raiseCost ν (2*i+3)) :
    Rv+winErr i Sl Ss a σ c b0 T T' θ κn Zi+
      2*(facW i*(EdS*‖Zi‖)+(2*(i+1)+4:ℕ)*‖Sn-Ss‖*σ^(2*(i+1)+4-1)*‖Z1‖*
        ‖((facW (i+1)/facW i) • (((n:ℝ)*ε) • riseL A (2*i+3))) Zi‖) ≤
      eta1B ν i n ε R1 δW a σ c b0 T' θ κn F Ed := by
  unfold eta1B
  have h1 := winErr_le i Sl Ss Zi ha hσ hc hb0 hT hTT hθ hκ hδ hZi
  have h2 := rise_sw_le (riseL A (2*i+3)) hL (2*(i+1)+4) (Sn-Ss) Z1 Zi (facW (i+1)/facW i) ((n:ℝ)*ε) hσ hSn
    hZ1 hZi hRC
  have hF : 0 ≤ F := (norm_nonneg _).trans hZi
  have hE0 : 0 ≤ facW i := (facW_pos i).le
  have h3 : facW i*(EdS*‖Zi‖) ≤ facW i*(Ed*F) := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul hEd hZi (norm_nonneg _) (hEd0.trans hEd)) hE0
  push_cast at h2 ⊢
  linarith

variable {nS : ℕ → ℕ}

/-- **The level errors of the interval step are negligible.** -/
theorem negl_eta1 (hn : Tendsto nS atTop atTop) (ν : ℝ) (iS : ℕ → ℕ) {A a σ c b0 θ κ ℓ1 : ℝ} (ha : 0 ≤ a)
    (hσ : 0 ≤ σ) (hc : 0 ≤ c) (hk : ∀ᶠ k in atTop,(iS k:ℝ)+4 ≤ A*((mStar (nS k):ℝ)+1))
    (hi : Coarse nS (fun k => (iS k:ℝ))) (hi1 : ∀ᶠ k in atTop,iS k+1 ≤ mStar (nS k)+1) (hℓ : 0 ≤ ℓ1)
    {εS R1S KS FS EdS : ℕ → ℝ} (hnε : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1) (hR : Negl nS R1S) (hK : Coarse nS KS)
    (hF : Coarse nS FS) (hEd : Negl nS EdS) :
    Negl nS (fun k => eta1B ν (iS k) (nS k) (εS k) (R1S k) (KS k/nS k) a σ c b0 (EulerSum.Ustar (nS k)) θ
      (κ/nS k) (FS k) (EdS k)) := by
  have hw := coarse_facW hn iS (hi1.mono fun k h => by omega)
  have hw1 := coarse_facW hn (fun k => iS k+1) hi1
  have hr : Coarse nS (fun k => abs (facW (iS k+1)/facW (iS k))) :=
    hw1.mono (Eventually.of_forall fun k => by
      rw [abs_abs,abs_of_pos (div_pos (facW_pos _) (facW_pos _)),abs_of_pos (facW_pos _)]
      exact div_le_self (facW_pos _).le (one_le_facW _))
  have hj : Coarse nS (fun k => (((2*(iS k+1)+4:ℕ)):ℝ)) :=
    ((hi.mul hn (Coarse.const hn 2)).add hn (Coarse.const hn 6)).mono
      (Eventually.of_forall fun k => le_of_eq (by push_cast; ring_nf))
  have hk' : ∀ᶠ k in atTop,((iS k+1:ℕ):ℝ)+4 ≤ (2*A+5)*((mStar (nS k):ℝ)+1) := by
    filter_upwards [hk] with k hk
    have : (0:ℝ) ≤ mStar (nS k) := Nat.cast_nonneg _
    have : (0:ℝ) ≤ A*((mStar (nS k):ℝ)+1) := le_trans (by positivity) hk
    push_cast; nlinarith
  have hpw : Coarse nS (fun k => σ^(2*(iS k+1)+4-1)) :=
    (coarse_wpow hn (fun k => iS k+1) hσ 3 hk').mono (Eventually.of_forall fun k => le_of_eq (by
      congr 2))
  have hRC : Coarse nS (fun k => raiseCost ν (2*iS k+3)) :=
    coarse_raiseCost hn ν (((hi.mul hn (Coarse.const hn 2)).add hn (Coarse.const hn 3)).mono
      (Eventually.of_forall fun k => le_of_eq (by push_cast; ring_nf)))
  have hX : Coarse nS (fun k => (((2*(iS k+1)+4:ℕ)):ℝ)*σ^(2*(iS k+1)+4-1)*FS k*
      (abs (facW (iS k+1)/facW (iS k))*(raiseCost ν (2*iS k+3)*FS k))) :=
    ((hj.mul hn hpw).mul hn hF).mul hn (hr.mul hn (hRC.mul hn hF))
  have h4 := negl_rise_sw hn (κ:=κ) hℓ hnε hX
  have h3 : Negl nS (fun k => facW (iS k)*(EdS k*FS k)) :=
    (hEd.mul_coarse hn (hw.mul hn hF)).mono (Eventually.of_forall fun k => le_of_eq (by ring_nf))
  have h2 := negl_winB hn iS (b0:=b0) (θ:=θ) (κ:=κ) ha hσ hc hk hi hK hF
  refine (hR.add hn (h2.add hn ((h3.add hn h4).mul_coarse hn (Coarse.const hn 2)))).mono
    (Eventually.of_forall fun k => le_of_eq ?_)
  unfold eta1B
  congr 1
  ring

end
end SlabHeat3D
