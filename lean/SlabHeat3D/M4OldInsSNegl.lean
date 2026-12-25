import SlabHeat3D.M4NewErrSNegl
import SlabHeat3D.M4InsNegl

/-!
# M4: the weighted old-leg and insertion errors are negligible

In `desc_rec_all_S` the old-leg and insertion errors of `desc_rec` carry the weight factor
`wS=(max1c_S)^{d+3}(2C_s(2(1+1/μ_s))^3)^3` (the output weight expanded in physical rows, summed with
the offsets). At `d=2i+3` with `i+4≤A(m_*+1)` it is coarse (`coarse_wS`), so the errors stay
negligible (`negl_oldBS`, `negl_insSumS`), from `negl_oldB`, `negl_insSum`.
-/

namespace SlabHeat3D
open Filter Finset
noncomputable section

variable {nS : ℕ → ℕ}

theorem coarse_wS (hn : Tendsto nS atTop atTop) (iS : ℕ → ℕ) {A cS Cs μs : ℝ}
    (hk : ∀ᶠ j in atTop,(iS j:ℝ)+4 ≤ A*((mStar (nS j):ℝ)+1)) :
    Coarse nS (fun j => wS cS Cs μs (2*iS j+3)) := by
  have h := (coarse_wpow hn iS (σ:=max 1 cS) (zero_le_one.trans (le_max_left _ _)) 6 hk).mul hn
    (Coarse.const hn ((2*Cs*(2*(1+1/μs))^3)^3))
  exact h.mono (Eventually.of_forall fun j => le_of_eq (by unfold wS; ring_nf))

theorem negl_oldBS (hn : Tendsto nS atTop atTop) (ν : ℝ) (CS RS US XS AS BS b0S : ℕ → ℝ) (iS : ℕ → ℕ)
    {A cS Cs μs : ℝ} (hk : ∀ᶠ j in atTop,(iS j:ℝ)+4 ≤ A*((mStar (nS j):ℝ)+1))
    (Cl κ μ : ℝ) (hd : Coarse nS (fun j => ((2*iS j+3:ℕ):ℝ))) (hC0 : ∀ j,0<CS j) (hC : Coarse nS CS)
    (hX : Coarse nS XS) (hB0 : ∀ j,0 ≤ BS j) (hB : Coarse nS BS) (hb : Coarse nS b0S)
    (hCl : 0 ≤ Cl) (hμ : 0<μ) (hU0 : ∀ j,0 ≤ US j) (hX0 : ∀ j,0 ≤ XS j)
    (hA0 : ∀ j,0 ≤ AS j) (hA : Negl nS (fun j => AS j*(nS j:ℝ)^((9:ℝ)/20)))
    (hR0 : ∀ j,0 ≤ RS j) (hR : ∀ᶠ j in atTop,RS j ≤ (nS j:ℝ)^((1:ℝ)/20))
    (hU : Negl nS (fun j => US j*(Cl*Real.exp (US j*κ)*Real.exp (-(μ*RS j/2)))))
    (hdel : Negl nS (fun j => EulerSum.delay193 (US j))) :
    Negl nS (fun j => |b0S j| *(wS cS Cs μs (2*iS j+3)*
      oldB ν (nS j) (2*iS j+3) (CS j) (RS j) (US j) Cl κ μ (XS j) (AS j) (BS j))) := by
  have h := (negl_oldB hn ν CS RS US XS AS BS b0S (fun j => 2*iS j+3) Cl κ μ hd hC0 hC hX hB0 hB hb hCl hμ hU0
    hX0 hA0 hA hR0 hR hU hdel).mul_coarse hn (coarse_wS hn iS (cS:=cS) (Cs:=Cs) (μs:=μs) hk)
  exact h.mono (Eventually.of_forall fun j => le_of_eq (by ring_nf))

theorem negl_insSumS (hn : Tendsto nS atTop atTop) (ν : ℝ) (CS BS b0S XS AS SaS rS : ℕ → ℝ)
    (iS lS : ℕ → ℕ) {A cS Cs μs : ℝ} (hk : ∀ᶠ j in atTop,(iS j:ℝ)+4 ≤ A*((mStar (nS j):ℝ)+1))
    (Xf Af : ℕ → ℕ → ℝ) (hd : Coarse nS (fun j => ((2*iS j+3:ℕ):ℝ)))
    (hC0 : ∀ j,0<CS j) (hC : Coarse nS CS) (hB0 : ∀ j,0 ≤ BS j) (hB : Coarse nS BS)
    (hb0 : ∀ j,0 ≤ b0S j) (hb : Coarse nS b0S) (he : Coarse nS (fun j => Real.exp (b0S j*BS j)))
    (hX : Coarse nS XS) (hXf : ∀ j l',0 ≤ Xf j l' ∧ Xf j l' ≤ XS j)
    (hAf : ∀ j l',0 ≤ Af j l' ∧ Af j l' ≤ AS j) (hA : Negl nS (fun j => AS j*(nS j:ℝ)^((9:ℝ)/20)))
    (hSa : ∀ j,0 ≤ SaS j) (hW : Coarse nS (fun j => (lS j:ℝ)*(1+((2*iS j+3+3:ℕ):ℝ)*SaS j)^(lS j)))
    (hr0 : ∀ j,0 ≤ rS j) (hrB : ∀ j,rS j ≤ BS j) :
    Negl nS (fun j => ∑ m ∈ range (lS j),|b0S j| *Real.exp (b0S j*BS j)*
      (wS cS Cs μs (2*iS j+3)*insB ν (nS j) (2*iS j+3) (m+1) (SaS j) (CS j) (b0S j/nS j) (Xf j (lS j-(m+1)))
        (nS j*rS j) (Af j (lS j-(m+1))) (BS j))) := by
  have h := (negl_insSum hn ν CS BS b0S XS AS SaS rS (fun j => 2*iS j+3) lS Xf Af hd hC0 hC hB0 hB hb0 hb he hX
    hXf hAf hA hSa hW hr0 hrB).mul_coarse hn (coarse_wS hn iS (cS:=cS) (Cs:=Cs) (μs:=μs) hk)
  refine h.mono (Eventually.of_forall fun j => le_of_eq ?_)
  rw [sum_mul]; congr 1; refine sum_congr rfl fun m _ => by ring

end
end SlabHeat3D
