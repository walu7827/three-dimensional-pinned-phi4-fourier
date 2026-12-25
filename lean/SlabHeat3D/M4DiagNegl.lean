import SlabHeat3D.M4ReadNegl

/-!
# M4: the diagonal second-order error of the fourth identity is negligible

growing.tex, le:gr-identities, fourth line, "up to errors that are negligible after multiplication
by the coarse factors". After `diag_qB`, `pair_second_q` and `diagQ_le`, the error of the
middle (second-order) term, multiplied by `n` and divided by the volume normalization, is
`nε²·Gq·(√count(r_b)·tq(4r_*,c,δ,β,ℓ)+e^{-rate·r_b}ℓ+εℓ)` with `ℓ` the coefficient length.
This is negligible (`negl_diag`) when `nε²` is bounded, `ε` negligible, the degree `O(mStar n)`,
`ρ` and `ℓ` coarse, the row constants bounded, the row errors `O(cutErr(r_*))`, and the reading
`β=A·brk(n,U_*)+P(U_*/n)srcB` with coarse `A` and `srcB/√n`.
-/

namespace SlabHeat3D.EulerSum
open Finset Filter
noncomputable section

variable (nS : ℕ → ℕ)

theorem coarse_of_bdd (hn : Tendsto nS atTop atTop) {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ j in atTop,|f j| ≤ C) :
    Coarse nS f :=
  (Coarse.const hn C).mono (by filter_upwards [h] with j hj; exact hj.trans (le_abs_self C))

/-- **The diagonal error of the fourth identity is negligible.** -/
theorem negl_diag (hn : Tendsto nS atTop atTop) {ν : ℝ} (p : 0<ν) (kS : ℕ → ℕ) {A0 : ℝ}
    (hk : ∀ᶠ j in atTop,(kS j:ℝ)+4 ≤ A0*((mStar (nS j):ℝ)+1))
    (ρS : ℕ → ℝ) (hρ : Coarse nS ρS) (hρ0 : ∀ j,0 ≤ ρS j) {CL : ℝ} (CL1 : 1 ≤ CL)
    (εS : ℕ → ℝ) (hε : Negl nS εS) {ℓ' : ℝ} (hnε : ∀ᶠ j in atTop,|(nS j:ℝ)*εS j^2| ≤ ℓ')
    (cS δS lenS AS sS : ℕ → ℝ) {P C0 C1 t L : ℝ} (ht : 0<t) (hL : 0<L)
    (hc : ∀ᶠ j in atTop,|cS j| ≤ C0) (hδ : ∀ᶠ j in atTop,|δS j| ≤ C1*cutErr t L (rStar (nS j)))
    (hlen : Coarse nS lenS) (hA : Coarse nS AS) (hs : Coarse nS sS) :
    Negl nS (fun j => (nS j:ℝ)*εS j^2*Gq ν (ρS j) (kS j) CL*
      (Real.sqrt (count194 (rbStar (nS j)))*
        tq (rStar (nS j)+rStar (nS j)+(rStar (nS j)+rStar (nS j))) (cS j) (δS j)
          (AS j*brk (nS j) (Ustar (nS j))+P*(Ustar (nS j)/nS j)*(Real.sqrt (nS j)*sS j)) (lenS j)+
       erate ν (2*kS j+6) (rbStar (nS j))*lenS j+εS j*lenS j)) := by
  set R := fun j => rStar (nS j)+rStar (nS j)+(rStar (nS j)+rStar (nS j))
  set β := fun j => AS j*brk (nS j) (Ustar (nS j))+P*(Ustar (nS j)/nS j)*(Real.sqrt (nS j)*sS j)
  set sq := fun j => Real.sqrt (count194 (rbStar (nS j)))
  have hsq : Coarse nS sq := coarse_sqrt_count nS hn
  have hcc : Coarse nS cS := coarse_of_bdd nS hn hc
  -- the four pieces
  have Na : Negl nS (fun j => (2*cS j^2*sq j)*((2*((R j:ℕ):ℝ)+1)^3*β j)) := by
    have := (negl_beta nS hn AS sS hA hs P).mul_coarse hn
      (((Coarse.const hn 2).mul hn (hcc.pow hn 2)).mul hn hsq)
    refine this.mono (Eventually.of_forall fun j => le_of_eq ?_)
    simp only [R,β]; ring_nf
  have Nδ : Negl nS δS := by
    have h1 := (negl_rpow (nS:=nS) 1 one_pos).mul_coarse hn (Coarse.const hn |C1|)
    refine h1.mono ?_
    filter_upwards [hδ,negl_cut_err nS hn ht hL 1] with j h1 h2
    have c0 := cutErr_nonneg ht hL.le (rStar (nS j))
    have a1 : C1*cutErr t L (rStar (nS j)) ≤ |C1| *cutErr t L (rStar (nS j)) :=
      mul_le_mul_of_nonneg_right (le_abs_self C1) c0
    refine h1.trans (a1.trans ?_)
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (nS j:ℝ)^(-(1:ℝ))),abs_abs]
    nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg C1)]
  have Nb : Negl nS (fun j => (2*cS j*sq j*lenS j)*δS j) :=
    Nδ.mul_coarse hn ((((Coarse.const hn 2).mul hn hcc).mul hn hsq).mul hn hlen) |>.mono
      (Eventually.of_forall fun j => le_of_eq (by ring_nf))
  have Nc : Negl nS (fun j => erate ν (2*kS j+6) (rbStar (nS j))*lenS j) :=
    (negl_erate' nS hn p kS hk).mul_coarse hn hlen
  have Nd : Negl nS (fun j => εS j*lenS j) := hε.mul_coarse hn hlen
  have Nsum := ((Na.add hn Nb).add hn Nc).add hn Nd
  have Cout : Coarse nS (fun j => (nS j:ℝ)*εS j^2*Gq ν (ρS j) (kS j) CL) :=
    (coarse_of_bdd nS hn hnε).mul hn (coarse_Gq nS kS ρS hn hk hρ hρ0 CL1 p)
  refine (Nsum.mul_coarse hn Cout).mono (Eventually.of_forall fun j => le_of_eq ?_)
  congr 1
  simp only [tq_eq]
  ring

end
end SlabHeat3D.EulerSum
