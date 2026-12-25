import SlabHeat3D.M4DirLevelHS
import SlabHeat3D.M4Ret2CorrL
import SlabHeat3D.M4DirKc

/-!
# M4, pr:dir-energy: the correction `K_c` of one level

The second line keeps the commutator `6C_m`, `C_m=\sum_rP_{φ_r}[J,H_r]` (`ret2_slab`, `level_hS_ret`).
With `K_c=12b_0\sum_rP_{φ_r}H_r` the generator on the correction cancels it up to `[P_φ,J]H_r` and the
root perturbation (`corr_split`, `corr_leg`): `B^TK_c+K_cB+2b_0\,6C_m=12b_0(B^T\tilde K+\tilde KB+C_m)`.
So `hKk` of `level_full` holds with `P` this matrix (`level_hK`), and `hPc` is `corr_tensor`
(`level_corr`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor
open scoped Matrix.Norms.L2Operator

/-- **The correction of one level**: `hKk` and `hPc` of `level_full`. -/
theorem level_corr {ν : ℝ} (hν : 0<ν) {L G GH : ℝ} (hL : 0 ≤ L) (hG0 : 0 ≤ G) (hGH : 0 ≤ GH) {ζ : ℝ}
    (hζ : 0<ζ) :
    ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ n ≥ N,∀ M (_ : NeZero M) {ι : Type} [Fintype ι] (φ : ι → ℝ → ℝ),
      (∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|φ r x-φ r y| ≤ L*|x-y|) →
      (∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,|φ r x| ≤ G) →
      ∀ H : ι → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,
      (∀ r v,∑ x,(H r *ᵥ v) x^2 ≤ GH^2*∑ x,v x^2) →
      ∀ {U U1 : Matrix (Site n M) (Site n M) ℝ},Uᵀ=U → ∀ {e Ld s δ : ℝ},0<s → 0 ≤ Ld → ‖U-U1‖ ≤ e →
      (∀ x y,|(U1-bareRoot ν n M) x y| ≤ Ld*Real.exp (-s*faceDist x y)) → 0<δ →
      ∀ {b0 : ℝ},0 ≤ b0 → ∀ {Sn Ss Kc' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ},Sn.PosSemidef →
      ∀ {c e' κ' : ℝ},0 ≤ c → 1 ≤ c → ‖Sn‖ ≤ c → ‖Ss‖ ≤ c → ‖Ss-Sn‖ ≤ e' →
      (∀ y,|bil (symP Kc') y y| ≤ κ'*∑ x,y x^2) → ∀ {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j),
      let Kt := ∑ r,posJ (n:=n) (M:=M) (φ r)*H r
      let K := (12*b0) • Kt
      let B := (energyDriftMatrix U)ᵀ
      let Cm := ∑ r,posJ (n:=n) (M:=M) (φ r)*(perGen ν n M*H r-H r*perGen ν n M)
      let X := Bᵀ*K+K*B+(2*b0) • ((6:ℝ) • Cm)
      (∑ h,wLeg Sn h (Bᵀ*K+K*B-(1/(n:ℝ)) • symP Kc') Z+2*b0*∑ h,wLeg Ss h ((6:ℝ) • Cm) Z ≤
        ∑ h,wLeg Sn h X Z+(1/(n:ℝ))*κ'*∑ h,wLeg Sn h 1 Z+2*b0*(j*(j*c^(j-1)*e'*‖(6:ℝ) • Cm‖*‖Z‖^2))) ∧
      ∑ h,wLeg Sn h X Z ≤ ∑ h,wLeg Sn h ((12*b0*Fintype.card ι*ζ+12*b0*‖Kt‖*(δ+δ⁻¹*(4*e^2))) • (1 : Matrix _ _ ℝ)+
        (12*b0*Fintype.card ι*C) • faceBand R+(12*b0*‖Kt‖*δ⁻¹*(4*(Ld*faceC s)^2+8)) • wdiag (faceWt s)) Z := by
  obtain ⟨R,N,C,hC,hcl⟩ := corr_leg hν hL hG0 hGH hζ
  refine ⟨R,max N 1,C,hC,?_⟩
  intro n hn M _ ι _ φ hφL hφG H hH U U1 hU e Ld s δ hs hLd hUe hU1 hδ b0 hb0 Sn Ss Kc' hSn c e' κ' hc hc1 h1 h2
    he hK' j Z Kt K B Cm X
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn0 : 0<n := lt_of_lt_of_le zero_lt_one (le_of_max_le_right hn)
  have hXe : X=(12*b0) • (Bᵀ*Kt+Kt*B+Cm) := by
    simp only [X,K,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul]
    congr 1; ring_nf
  have hXb : ∀ y,bil X y y ≤ (12*b0*Fintype.card ι)*(ζ*∑ x,y x^2+C*bil (faceBand R) y y)+
      (12*b0*‖Kt‖)*(δ*wsum (fun _ => 1) y+δ⁻¹*(4*e^2*wsum (fun _ => 1) y+
        (4*(Ld*faceC s)^2+8)*wsum (fun x => Real.exp (-s*faceDepth x)) y)) := by
    intro y
    have k := hcl n hnN M ‹_› φ hφL hφG H hH hU hs hLd hUe hU1 hδ y
    rw [hXe,bil_smul]
    have := mul_le_mul_of_nonneg_left k (by positivity : (0:ℝ) ≤ 12*b0)
    calc _ ≤ _ := this
      _ = _ := by ring
  have hS6 : Sn.PosSemidef := hSn
  refine ⟨?_,?_⟩
  · have k := level_hK (B:=B) (K:=K) (K':=Kc') (Cm:=(6:ℝ) • Cm) (P:=X) hSn hc hc1 h1 h2
      he hb0 hn0 (fun y => le_refl _) hK' Z
    exact k
  · exact corr_tensor hS6 R hXb Z

end SlabHeat3D
