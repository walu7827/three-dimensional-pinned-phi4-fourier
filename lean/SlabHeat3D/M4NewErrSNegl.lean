import SlabHeat3D.M4DegSmall
import SlabHeat3D.M4NewErrNegl
import SlabHeat3D.M4RetInsS

/-!
# M4: the weighted new-leg error is negligible

`newErrS` (the error of `newest_gen_S`, weight `S` with `‖S‖≤c_S`) is `newErr` with the kernel
majorant and its cap multiplied by `c_S^{j-1}` (`newErrS_eq`). Powers `σ^{2i+d}` of a fixed `σ`
at degrees `i+4≤A(m_*+1)` are coarse (`coarse_wpow`: `σ^{2i+d}\le e^{C(i+4)^4}`), so
`negl_newErrS` follows from `negl_newErr`: le:dir-return, "All additive errors of
Lemma le:gr-identities therefore cost at most an extra `C^j`".
-/

namespace SlabHeat3D
open Filter
noncomputable section

theorem newErrS_eq (n i : ℕ) (b0 s r T Zs Zd Cd C0 : ℝ) (g0 : ℝ → ℝ) (cS : ℝ) :
    newErrS n i b0 s r T Zs Zd Cd C0 g0 cS=
      newErr n i b0 s r T Zs Zd Cd (cS^(2*i+4-1)*C0) (fun t => cS^(2*i+4-1)*g0 t) := by
  unfold newErrS newErr; ring_nf

variable {nS : ℕ → ℕ}

/-- **Powers of a fixed weight bound at the degree are coarse.** -/
theorem coarse_wpow (hn : Tendsto nS atTop atTop) (iS : ℕ → ℕ) {A σ : ℝ} (hσ : 0 ≤ σ) (d : ℕ)
    (hk : ∀ᶠ j in atTop,(iS j:ℝ)+4 ≤ A*((mStar (nS j):ℝ)+1)) :
    Coarse nS (fun j => σ^(2*iS j+d)) := by
  set L := Real.log (max 1 σ)
  have hL : 0 ≤ L := Real.log_nonneg (le_max_left _ _)
  refine (EulerSum.coarse_deg_exp nS hn iS (C:=(2+d)*L) (by positivity) hk).mono (Eventually.of_forall fun j => ?_)
  rw [abs_of_nonneg (by positivity),abs_of_pos (Real.exp_pos _)]
  set t := (iS j:ℝ)+4
  have ht : 1 ≤ t := by simp only [t]; have := (Nat.cast_nonneg (α:=ℝ) (iS j)); linarith
  have h1 : σ^(2*iS j+d) ≤ (max 1 σ)^(2*iS j+d) := pow_le_pow_left₀ hσ (le_max_right _ _) _
  have h2 : (max 1 σ)^(2*iS j+d)=Real.exp (((2*iS j+d:ℕ):ℝ)*L) := by
    rw [← Real.exp_log (pow_pos (lt_of_lt_of_le one_pos (le_max_left 1 σ)) _),Real.log_pow]
  have h3 : ((2*iS j+d:ℕ):ℝ) ≤ (2+d)*t^4 := by
    have : t ≤ t^4 := by
      calc t = t^1 := (pow_one t).symm
        _ ≤ t^4 := pow_le_pow_right₀ ht (by norm_num)
    push_cast
    have hd : (0:ℝ) ≤ d := Nat.cast_nonneg _
    have hi : (iS j:ℝ) ≤ t := by simp only [t]; linarith
    nlinarith
  rw [h2] at h1
  refine h1.trans (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_right h3 hL
  linarith

/-- **The weighted new-leg error is negligible.** -/
theorem negl_newErrS (hn : Tendsto nS atTop atTop) (iS : ℕ → ℕ) {A σ : ℝ} (hσ : 0 ≤ σ)
    (hk : ∀ᶠ j in atTop,(iS j:ℝ)+4 ≤ A*((mStar (nS j):ℝ)+1))
    (b0S sS rS TS ZsS ZdS CdS C0S : ℕ → ℝ)
    (g0S : ℕ → ℝ → ℝ) (hi : Coarse nS (fun j => (iS j:ℝ))) (hb : Coarse nS b0S) (hs : Coarse nS sS)
    (hZs0 : ∀ j,0 ≤ ZsS j) (hZs : Coarse nS ZsS) (hZd : Coarse nS ZdS) (hC0 : Coarse nS C0S)
    (h1 : Negl nS (fun j => Real.sqrt (TS j*CdS j)*TS j)) (h2 : Negl nS (fun j => TS j*(TS j*CdS j)))
    (htail : Negl nS (fun j => ∫ t in TS j..nS j*rS j,g0S j t))
    (hhead : Coarse nS (fun j => ∫ t in (0)..TS j,g0S j t))
    (hTn : Negl nS (fun j => TS j/nS j)) :
    Negl nS (fun j => newErrS (nS j) (iS j) (b0S j) (sS j) (rS j) (TS j) (ZsS j) (ZdS j) (CdS j) (C0S j) (g0S j) σ) := by
  have hw : Coarse nS (fun j => σ^(2*iS j+4-1)) :=
    (coarse_wpow hn iS hσ 3 hk).mono (Eventually.of_forall fun j => le_of_eq (by congr 2))
  have e : ∀ j,∀ a b : ℝ,(∫ t in a..b,σ^(2*iS j+4-1)*g0S j t)=σ^(2*iS j+4-1)*∫ t in a..b,g0S j t :=
    fun j a b => intervalIntegral.integral_const_mul _ _
  have := negl_newErr hn iS b0S sS rS TS ZsS ZdS CdS (fun j => σ^(2*iS j+4-1)*C0S j)
    (fun j t => σ^(2*iS j+4-1)*g0S j t) hi hb hs hZs0 hZs hZd (hw.mul hn hC0) h1 h2
    ((htail.mul_coarse hn hw).mono (Eventually.of_forall fun j => le_of_eq (by rw [e]; ring_nf)))
    ((hhead.mul hn hw).mono (Eventually.of_forall fun j => le_of_eq (by rw [e]; ring_nf))) hTn
  exact this.mono (Eventually.of_forall fun j => le_of_eq (by rw [newErrS_eq]))

end
end SlabHeat3D
