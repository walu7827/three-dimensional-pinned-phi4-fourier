import SlabHeat3D.M4OldInsSNegl
import SlabHeat3D.M4WeightSwitch

/-!
# M4: the weight switch errors of the descent are negligible

`desc_slab_S` adds two errors for the switch of the return weight from `S_s` to its local part
`S_l`, both linear in `δ=‖S_s-S_l‖=O(1/n)` (`ss_sloc_norm`):
`|nε|(d+2)(d+3)ρ_d(d+3)δσ^{d+2}‖Z_{i+1}‖`, with `nεδ\le εK`, and
`|b_0|T'retGK(δ)‖Z_i‖`, with `retGK(δ)=δ·retGK(1)` (`retGK_eq`) and `T'δ\le U_*K/n`.
Along a sequence with `ε` negligible and the rest coarse both are negligible (`negl_switch_desc`,
`negl_switch_ret`).
-/

namespace SlabHeat3D
open Filter
noncomputable section

theorem retGK_eq (i : ℕ) (a σ δ : ℝ) : retGK i a σ δ=δ*retGK i a σ 1 := by unfold retGK; ring

variable {nS : ℕ → ℕ}

theorem coarse_retGK1 (hn : Tendsto nS atTop atTop) (iS : ℕ → ℕ) {A a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 ≤ σ)
    (hk : ∀ᶠ j in atTop,(iS j:ℝ)+4 ≤ A*((mStar (nS j):ℝ)+1)) (hi : Coarse nS (fun j => (iS j:ℝ))) :
    Coarse nS (fun j => retGK (iS j) a σ 1) := by
  have hj : Coarse nS (fun j => ((2*iS j+4:ℕ):ℝ)) :=
    ((hi.mul hn (Coarse.const hn 2)).add hn (Coarse.const hn 4)).mono
      (Eventually.of_forall fun j => le_of_eq (by push_cast; ring_nf))
  have hw := coarse_wpow hn iS (σ:=max σ ((a^2*σ)^3)) (le_max_of_le_left hσ) 3 hk
  have h := (((Coarse.const hn 6).mul hn hj).mul hn hj).mul hn ((Coarse.const hn (1+3*(a^2*1)*(a^2*σ)^2)).mul hn hw)
  refine h.mono (Eventually.of_forall fun j => le_of_eq ?_)
  unfold retGK
  rw [show 2*iS j+4-1=2*iS j+3 by omega]; ring_nf

/-- **The switch of the return weight in the old window.** -/
theorem negl_switch_ret (hn : Tendsto nS atTop atTop) (iS : ℕ → ℕ) {A a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 ≤ σ)
    (hk : ∀ᶠ j in atTop,(iS j:ℝ)+4 ≤ A*((mStar (nS j):ℝ)+1)) (hi : Coarse nS (fun j => (iS j:ℝ)))
    (b0S δS KS ZS : ℕ → ℝ) (hb : Coarse nS b0S) (hK : Coarse nS KS) (hZ : Coarse nS ZS)
    (hδ0 : ∀ j,0 ≤ δS j) (hδ : ∀ j,δS j ≤ KS j/nS j) :
    Negl nS (fun j => |b0S j| *(EulerSum.Ustar (nS j)*retGK (iS j) a σ (δS j))*ZS j) := by
  have hU : Negl nS (fun j => EulerSum.Ustar (nS j)/nS j) :=
    (negl_cut_inputs hn (fun _ => 0) (fun _ => 0) (Coarse.const hn 0) (fun _ => le_rfl)
      (fun _ => by simp)).2.2
  have hb' : Coarse nS (fun j => |b0S j|) := hb.mono (Eventually.of_forall fun j => by rw [abs_abs])
  have hKa : Coarse nS (fun j => |KS j|) := hK.mono (Eventually.of_forall fun j => by rw [abs_abs])
  have hZa : Coarse nS (fun j => |ZS j|) := hZ.mono (Eventually.of_forall fun j => by rw [abs_abs])
  have h := (hU.mul_coarse hn (((hb'.mul hn hKa).mul hn (coarse_retGK1 hn iS ha hσ hk hi)).mul hn hZa))
  refine h.mono ?_
  filter_upwards [npos_eventually hn] with j h1
  have n0 : (0:ℝ)<nS j := by linarith
  have U0 : 0 ≤ EulerSum.Ustar (nS j) := by unfold EulerSum.Ustar; positivity
  have R0 : 0 ≤ retGK (iS j) a σ 1 := by
    unfold retGK; have : 0 ≤ (max σ ((a^2*σ)^3))^(2*iS j+4-1) := pow_nonneg (le_max_of_le_left hσ) _
    positivity
  rw [retGK_eq]
  have hδ' : δS j ≤ |KS j|/nS j := (hδ j).trans (div_le_div_of_nonneg_right (le_abs_self _) n0.le)
  have p0 : 0 ≤ EulerSum.Ustar (nS j)*(δS j*retGK (iS j) a σ 1) := mul_nonneg U0 (mul_nonneg (hδ0 j) R0)
  rw [abs_mul,abs_mul,abs_abs,abs_of_nonneg p0]
  refine le_trans ?_ (le_abs_self _)
  have q : EulerSum.Ustar (nS j)*(δS j*retGK (iS j) a σ 1) ≤ EulerSum.Ustar (nS j)*((|KS j|/nS j)*retGK (iS j) a σ 1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ' R0) U0
  have e : EulerSum.Ustar (nS j)/nS j*(|b0S j| * |KS j| * retGK (iS j) a σ 1 * |ZS j|)=
      |b0S j| * (EulerSum.Ustar (nS j)*((|KS j|/nS j)*retGK (iS j) a σ 1)) * |ZS j| := by field_simp
  rw [e]
  have := abs_nonneg (b0S j); have := abs_nonneg (ZS j)
  gcongr

theorem coarse_raiseCost (hn : Tendsto nS atTop atTop) (ν : ℝ) {dS : ℕ → ℕ} (hd : Coarse nS (fun j => (dS j:ℝ))) :
    Coarse nS (fun j => raiseCost ν (dS j)) := by
  have h := ((((hd.add hn (Coarse.const hn 1)).pow hn 2).mul hn (hd.add hn (Coarse.const hn 2))).mul hn
    (hd.add hn (Coarse.const hn 3))).mul hn (Coarse.const hn (1/ν^6))
  refine (Coarse.sqrt' hn h).mono (Eventually.of_forall fun j => le_of_eq ?_)
  unfold raiseCost; congr 2; ring

/-- **The switch of the output weight of the descent.** -/
theorem negl_switch_desc (hn : Tendsto nS atTop atTop) (ν : ℝ) (iS : ℕ → ℕ) {A σ : ℝ} (hσ : 0 ≤ σ)
    (hk : ∀ᶠ j in atTop,(iS j:ℝ)+4 ≤ A*((mStar (nS j):ℝ)+1)) (hi : Coarse nS (fun j => (iS j:ℝ)))
    (εS δS KS ZS : ℕ → ℝ) (he : Negl nS εS) (hK : Coarse nS KS) (hZ : Coarse nS ZS)
    (hδ0 : ∀ j,0 ≤ δS j) (hδ : ∀ j,δS j ≤ KS j/nS j) :
    Negl nS (fun j => |(nS j:ℝ)*εS j| *(((2*iS j+3+3).factorial/(2*iS j+3+1).factorial)*raiseCost ν (2*iS j+3)*
      ((2*iS j+3+3:ℕ)*δS j*σ^(2*iS j+3+3-1)*ZS j))) := by
  have hd : Coarse nS (fun j => ((2*iS j+3:ℕ):ℝ)) :=
    ((hi.mul hn (Coarse.const hn 2)).add hn (Coarse.const hn 3)).mono
      (Eventually.of_forall fun j => le_of_eq (by push_cast; ring_nf))
  have hF : Coarse nS (fun j => (((2*iS j+3+3).factorial:ℝ)/((2*iS j+3+1).factorial:ℝ))) :=
    ((hd.add hn (Coarse.const hn 2)).mul hn (hd.add hn (Coarse.const hn 3))).mono
      (Eventually.of_forall fun j => le_of_eq (by rw [fact_ratio]))
  have hj : Coarse nS (fun j => ((2*iS j+3+3:ℕ):ℝ)) :=
    (hd.add hn (Coarse.const hn 3)).mono (Eventually.of_forall fun j => le_of_eq (by push_cast; ring_nf))
  have hw : Coarse nS (fun j => σ^(2*iS j+3+3-1)) :=
    (coarse_wpow hn iS hσ 5 hk).mono (Eventually.of_forall fun j => le_of_eq (by congr 2))
  have ab : ∀ {f : ℕ → ℝ},Coarse nS f → Coarse nS (fun j => |f j|) := fun hf =>
    hf.mono (Eventually.of_forall fun j => by rw [abs_abs])
  have hR := coarse_raiseCost hn ν hd
  have hea : Negl nS (fun j => |εS j|) := he.mono (Eventually.of_forall fun j => by rw [abs_abs])
  have h := hea.mul_coarse hn ((((((ab hF).mul hn (ab hR)).mul hn (ab hj)).mul hn (ab hw)).mul hn (ab hZ)).mul hn (ab hK))
  refine h.mono ?_
  filter_upwards [npos_eventually hn] with j h1
  have n0 : (0:ℝ)<nS j := by linarith
  have e0 : δS j ≤ |KS j|/nS j := (hδ j).trans (div_le_div_of_nonneg_right (le_abs_self _) n0.le)
  have hnd : (nS j:ℝ)*δS j ≤ |KS j| := by rw [le_div_iff₀ n0] at e0; linarith
  set F := (((2*iS j+3+3).factorial:ℝ)/((2*iS j+3+1).factorial:ℝ))
  set R := raiseCost ν (2*iS j+3)
  set q := ((2*iS j+3+3:ℕ):ℝ)
  set w := σ^(2*iS j+3+3-1)
  have g0 : 0 ≤ |εS j| * (|F| * |R| * |q| * |w| * |ZS j| * |KS j|) := by positivity
  rw [abs_of_nonneg g0]
  have e1 : abs (|(nS j:ℝ)*εS j| * (F * R * (q * δS j * w * ZS j)))=
      |εS j| * (|F| * |R| * |q| * |w| * |ZS j|) * ((nS j:ℝ)*δS j) := by
    simp only [abs_mul,abs_abs,abs_of_nonneg n0.le,abs_of_nonneg (hδ0 j)]; ring
  rw [e1]
  have := mul_le_mul_of_nonneg_left hnd (by positivity : 0 ≤ |εS j| * (|F| * |R| * |q| * |w| * |ZS j|))
  linarith

end
end SlabHeat3D
