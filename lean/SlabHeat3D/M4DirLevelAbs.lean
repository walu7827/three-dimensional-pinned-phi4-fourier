import SlabHeat3D.M4DirSnBd

/-!
# M4, pr:dir-energy: absorbing one level

The right side of `dir_level_combine` at one level, with
* `P_B=-(κτ-ζ)\sum_hW^{S_s}_h(1)+C\sum_hW^{S_s}_h(E_R)` (`level_hP`),
* `F_r=(n-A_1)\sum_hW^{S_n}_h(Γ)`, `E_t=A_2F+A_3\sum_hW^{S_n}_h(1)` (`dir_transport_tenC`),
* `E_K\le c\sum_hW^{S_n}_h(1)+\sum_h(C_2W^{S_n}_h(E_R)+C_3W^{S_n}_h(w_σ))+E_{Kr}` (`level_hK`, `corr_tensor`),

is bounded by `-ξjN^{S_n}+` terms in `F=\sum_h‖(D_b)_h\mathsf C_jZ‖^2` and the given errors. The face terms
are paid by the friction (`face_pay_c`, `(1/4)^{j-1}\sum_l‖Γ_lZ‖^2\le\sum_hW^{S_n}_h(Γ)`); the margin of
(P1) becomes `-ξjN` through `N^{S_s}\le\frac32W^{S_s}_h(1)` and `W^{S_n}_h(1)\le4N^{S_n}`
(`wLeg_one_N`), `|N^{S_s}-N^{S_n}|\le jε_w‖Z‖^2` (`N_sub_norm`) and `‖Z‖^2\le4^jN^{S_n}`
(`N_lower_pow`). This is the per-level inequality `\mathcal H'+ξ_1\sum_ij_iN^S_i\le C\chi^2+η_*` of the
paper before summing over the levels.
-/

namespace SlabHeat3D
open Finset Matrix Tensor
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- **One level absorbed** (real-number form). -/
theorem level_absorb {j : ℕ} {LHS PB Fr Et EK EX E1 E2 EKr b0 s : ℝ}
    {N Ns G F Z2 W1s W1n WG Bs Bn Bw : ℝ}
    {m C C2 C3 Dn A1 A2 A3 c Dface ew ξ : ℝ}
    (hcomb : LHS ≤ PB-Fr+Et+2*b0*E1+2*E2+EK+EX-2*s*N)
    (hs : 0 ≤ s) (hN : 0 ≤ N) (hm : 0 ≤ m) (hc : 0 ≤ c) (hG : 0 ≤ G)
    (hPB : PB=-m*W1s+C*Bs) (hFr : Fr=(Dn-A1)*WG) (hEt : Et ≤ A2*F+A3*W1n)
    (hEK : EK ≤ c*W1n+C2*Bn+C3*Bw+EKr)
    (hpay : C*Bs+C2*Bn+C3*Bw ≤ Dface*(j*G+F))
    (hGW : (1/4:ℝ)^(j-1)*G ≤ WG) (hDn : 0 ≤ Dn-A1) (hfric : j*Dface ≤ (Dn-A1)*(1/4:ℝ)^(j-1))
    (h1s : (2/3:ℝ)*j*Ns ≤ W1s) (h1n : W1n ≤ 4*j*N) (hsw : N-Ns ≤ j*ew*Z2) (hZ : Z2 ≤ 4^j*N)
    (hsmall : m*(2/3)*j*(j*ew*4^j)+A3*(4*j)+c*(4*j) ≤ (m*(2/3)-ξ)*j) (hew : 0 ≤ ew) (hA3 : 0 ≤ A3) :
    LHS ≤ -ξ*j*N+(A2+Dface)*F+2*b0*E1+2*E2+EKr+EX := by
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  -- the face terms against the friction
  have f1 : (Dn-A1)*((1/4:ℝ)^(j-1)*G) ≤ Fr := by rw [hFr]; exact mul_le_mul_of_nonneg_left hGW hDn
  have f2 : j*Dface*G ≤ (Dn-A1)*(1/4:ℝ)^(j-1)*G := mul_le_mul_of_nonneg_right hfric hG
  -- the margin of (P1)
  have p1 : m*((2/3:ℝ)*j*Ns) ≤ m*W1s := mul_le_mul_of_nonneg_left h1s hm
  have p2 : m*(2/3)*j*(N-Ns) ≤ m*(2/3)*j*(j*ew*Z2) :=
    mul_le_mul_of_nonneg_left hsw (by positivity)
  have p3 : c*W1n ≤ c*(4*j*N) := mul_le_mul_of_nonneg_left h1n hc
  have hk : 0 ≤ m*(2/3)*j*(j*ew) := by positivity
  have p4 : m*(2/3)*j*(j*ew)*Z2 ≤ m*(2/3)*j*(j*ew)*(4^j*N) := mul_le_mul_of_nonneg_left hZ hk
  have p5 : A3*W1n ≤ A3*(4*j*N) := mul_le_mul_of_nonneg_left h1n hA3
  have p6 : (m*(2/3)*j*(j*ew*4^j)+A3*(4*j)+c*(4*j))*N ≤ (m*(2/3)-ξ)*j*N := mul_le_mul_of_nonneg_right hsmall hN
  have p7 : 0 ≤ 2*s*N := by positivity
  nlinarith

variable {n M : ℕ} [NeZero M]

/-- **The weight facts of `level_absorb`** from the bounds of `S_s,S_n` (`dir_transport_tenC`, `sn_bounds`). -/
theorem level_weights {j : ℕ} {Ss Sn : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hSs : Ss.PosSemidef) (hSs2 : ((3/2:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-Ss).PosSemidef)
    (hSn : Sn.PosSemidef) (hSn4 : (Sn-(1/4:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)).PosSemidef)
    (hSn7 : ((7/4:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-Sn).PosSemidef)
    (h1 : ‖Ss‖ ≤ 7/4) (h2 : ‖Sn‖ ≤ 7/4) {e : ℝ} (he : ‖Sn-Ss‖ ≤ e) (Z : Ten (SlabCoord (Site n M)) j) :
    let N := inner ℝ (prodOp (fun _ => Sn) Z) Z
    let Ns := inner ℝ (prodOp (fun _ => Ss) Z) Z
    (2/3:ℝ)*j*Ns ≤ ∑ h,wLeg Ss h 1 Z ∧ ∑ h,wLeg Sn h 1 Z ≤ 4*j*N ∧
      N-Ns ≤ j*(e*(7/4:ℝ)^(j-1))*‖Z‖^2 ∧ Ns-N ≤ j*(e*(7/4:ℝ)^(j-1))*‖Z‖^2 ∧ ‖Z‖^2 ≤ 4^j*N ∧ 0 ≤ N := by
  intro N Ns
  have hz : (Ss-(0:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)).PosSemidef := by
    rw [zero_smul,sub_zero]; exact hSs
  have a := (sum_wLeg_one_N (le_refl 0) hSs hSs2 hz Z).2
  have b := (sum_wLeg_one_N (by norm_num) hSn hSn7 hSn4 Z).1
  have c := N_sub_norm (by norm_num) h2 h1 Z
  have d := N_lower_pow hSn (by norm_num) hSn4 Z
  have hp : (0:ℝ) ≤ (7/4)^(j-1) := by positivity
  have hZ : (0:ℝ) ≤ ‖Z‖^2 := sq_nonneg _
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have e4 : ((4:ℝ)^j)*((1/4:ℝ)^j)=1 := by rw [← mul_pow]; norm_num
  have hpow : (0:ℝ) ≤ (1/4:ℝ)^j := by positivity
  have k : j*‖Sn-Ss‖*(7/4:ℝ)^(j-1)*‖Z‖^2 ≤ j*e*(7/4:ℝ)^(j-1)*‖Z‖^2 := by gcongr
  refine ⟨by linarith,by linarith,?_,?_,?_,?_⟩
  · have := (abs_le.mp c).2
    linarith
  · have := (abs_le.mp c).1
    linarith
  · have := mul_le_mul_of_nonneg_left d (by positivity : (0:ℝ) ≤ 4^j)
    rw [← mul_assoc,e4,one_mul] at this; exact this
  · have : 0 ≤ (1/4:ℝ)^j*‖Z‖^2 := mul_nonneg hpow hZ
    linarith

/-- **One level absorbed, with the first-line reading** (real-number form): as `level_absorb`, and the
harmonic first-line error `E_1\le k_1jN^{S_s}+D_H(jG+F)+E_{1r}` (`ret_weight_ten` with `first_line_hF`)
enters through `2b_0E_1`: its `N^{S_s}` part goes to the margin, its face part to the friction. -/
theorem level_absorb_full {j : ℕ} {LHS PB Fr Et EK EX E1 E2 EKr E1r b0 s : ℝ}
    {N Ns G F Z2 W1s W1n WG Bs Bn Bw : ℝ}
    {m C C2 C3 Dn A1 A2 A3 c Dface DH k1 ew ξ : ℝ}
    (hcomb : LHS ≤ PB-Fr+Et+2*b0*E1+2*E2+EK+EX-2*s*N)
    (hs : 0 ≤ s) (hN : 0 ≤ N) (hm : 0 ≤ m) (hc : 0 ≤ c) (hG : 0 ≤ G) (hb0 : 0 ≤ b0) (hk1 : 0 ≤ k1)
    (hPB : PB=-m*W1s+C*Bs) (hFr : Fr=(Dn-A1)*WG) (hEt : Et ≤ A2*F+A3*W1n)
    (hEK : EK ≤ c*W1n+C2*Bn+C3*Bw+EKr) (hE1 : E1 ≤ k1*j*Ns+DH*(j*G+F)+E1r)
    (hpay : C*Bs+C2*Bn+C3*Bw ≤ Dface*(j*G+F))
    (hGW : (1/4:ℝ)^(j-1)*G ≤ WG) (hDn : 0 ≤ Dn-A1) (hfric : j*(Dface+2*b0*DH) ≤ (Dn-A1)*(1/4:ℝ)^(j-1))
    (h1s : (2/3:ℝ)*j*Ns ≤ W1s) (h1n : W1n ≤ 4*j*N) (hsw : N-Ns ≤ j*ew*Z2) (hsw' : Ns-N ≤ j*ew*Z2)
    (hZ : Z2 ≤ 4^j*N)
    (hsmall : m*(2/3)*j*(j*ew*4^j)+A3*(4*j)+c*(4*j)+2*b0*k1*j*(1+j*ew*4^j) ≤ (m*(2/3)-ξ)*j)
    (hew : 0 ≤ ew) (hA3 : 0 ≤ A3) :
    LHS ≤ -ξ*j*N+(A2+Dface+2*b0*DH)*F+2*b0*E1r+2*E2+EKr+EX := by
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have f1 : (Dn-A1)*((1/4:ℝ)^(j-1)*G) ≤ Fr := by rw [hFr]; exact mul_le_mul_of_nonneg_left hGW hDn
  have f2 : j*(Dface+2*b0*DH)*G ≤ (Dn-A1)*(1/4:ℝ)^(j-1)*G := mul_le_mul_of_nonneg_right hfric hG
  have p1 : m*((2/3:ℝ)*j*Ns) ≤ m*W1s := mul_le_mul_of_nonneg_left h1s hm
  have p2 : m*(2/3)*j*(N-Ns) ≤ m*(2/3)*j*(j*ew*Z2) :=
    mul_le_mul_of_nonneg_left hsw (by positivity)
  have p3 : c*W1n ≤ c*(4*j*N) := mul_le_mul_of_nonneg_left h1n hc
  have hk : 0 ≤ m*(2/3)*j*(j*ew) := by positivity
  have p4 : m*(2/3)*j*(j*ew)*Z2 ≤ m*(2/3)*j*(j*ew)*(4^j*N) := mul_le_mul_of_nonneg_left hZ hk
  have p5 : A3*W1n ≤ A3*(4*j*N) := mul_le_mul_of_nonneg_left h1n hA3
  have q1 : 2*b0*E1 ≤ 2*b0*(k1*j*Ns+DH*(j*G+F)+E1r) := mul_le_mul_of_nonneg_left hE1 (by positivity)
  have hbk : 0 ≤ 2*b0*k1*j := by positivity
  have q2 : 2*b0*k1*j*(Ns-N) ≤ 2*b0*k1*j*(j*ew*Z2) := mul_le_mul_of_nonneg_left hsw' hbk
  have q3 : 2*b0*k1*j*(j*ew)*Z2 ≤ 2*b0*k1*j*(j*ew)*(4^j*N) :=
    mul_le_mul_of_nonneg_left hZ (by positivity)
  have p6 : (m*(2/3)*j*(j*ew*4^j)+A3*(4*j)+c*(4*j)+2*b0*k1*j*(1+j*ew*4^j))*N ≤ (m*(2/3)-ξ)*j*N :=
    mul_le_mul_of_nonneg_right hsmall hN
  have p7 : 0 ≤ 2*s*N := by positivity
  nlinarith

end
end SlabHeat3D
