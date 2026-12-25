import SlabHeat3D.M4DescNegl

/-!
# M4: the new-leg error of le:gr-identities, second line, is negligible

growing.tex, proof of le:gr-identities: "a descent of three new legs has symmetry factor six and
gives `T_ret`, where the other legs' propagation is replaced at cost `(1+t)n^{-1/4}` times a
coarse factor for `t≤U_*` and the kernel is completed from `U_*` to `n` at cost `U_*^{-c}`".
In `desc_rec` this is `newErr`: the near-invariance cost below the cut `T`
(`T·C_0(\sqrt{2Z_sTC_d}+TC_d)`, with `C_d=‖𝖢Z‖=n^{-1/2}`·coarse), the kernel tail
`∫_T^{nr}g_0`, and the time shift `T/n`. `negl_newErr`: these are negligible when
`T\sqrt{TC_d}`, `T^2C_d`, the tail and `T/n` are, and the rest is coarse.
-/

namespace SlabHeat3D
open Filter
noncomputable section

variable {nS : ℕ → ℕ}

theorem newErr_eq (n i : ℕ) (b0 s r T Zs Zd Cd C0 : ℝ) (g0 : ℝ → ℝ) (hZs : 0 ≤ Zs) :
    newErr n i b0 s r T Zs Zd Cd C0 g0 = |b0| *(6*((2*i+4:ℕ):ℝ)*(C0*(Real.sqrt (2*Zs)*Real.sqrt (T*Cd)*T+T*(T*Cd)))+
      3*(6*((2*i+4:ℕ):ℝ))*(∫ t in T..n*r,g0 t)*Zs+
      6*((2*i+4:ℕ):ℝ)*(∫ t in (0)..T,g0 t)*(s*Zs+Zd)*(T/n)) := by
  unfold newErr
  have e1 : (∫ t in T..n*r,6*((2*i+4:ℕ)*g0 t)) = 6*((2*i+4:ℕ):ℝ)*∫ t in T..n*r,g0 t := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
  have e2 : (∫ t in (0)..T,6*((2*i+4:ℕ)*g0 t)) = 6*((2*i+4:ℕ):ℝ)*∫ t in (0)..T,g0 t := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
  rw [e1,e2,show 2*Zs*(T*Cd) = (2*Zs)*(T*Cd) by ring,Real.sqrt_mul (by positivity)]
  ring

/-- **The new-leg error of the second line is negligible.** -/
theorem negl_newErr (hn : Tendsto nS atTop atTop) (iS : ℕ → ℕ) (b0S sS rS TS ZsS ZdS CdS C0S : ℕ → ℝ)
    (g0S : ℕ → ℝ → ℝ) (hi : Coarse nS (fun j => (iS j:ℝ))) (hb : Coarse nS b0S) (hs : Coarse nS sS)
    (hZs0 : ∀ j,0 ≤ ZsS j) (hZs : Coarse nS ZsS) (hZd : Coarse nS ZdS) (hC0 : Coarse nS C0S)
    (h1 : Negl nS (fun j => Real.sqrt (TS j*CdS j)*TS j)) (h2 : Negl nS (fun j => TS j*(TS j*CdS j)))
    (htail : Negl nS (fun j => ∫ t in TS j..nS j*rS j,g0S j t))
    (hhead : Coarse nS (fun j => ∫ t in (0)..TS j,g0S j t))
    (hTn : Negl nS (fun j => TS j/nS j)) :
    Negl nS (fun j => newErr (nS j) (iS j) (b0S j) (sS j) (rS j) (TS j) (ZsS j) (ZdS j) (CdS j) (C0S j) (g0S j)) := by
  have hI : Coarse nS (fun j => 6*((2*iS j+4:ℕ):ℝ)) :=
    ((Coarse.const hn 6).mul hn ((hi.mul hn (Coarse.const hn 2)).add hn (Coarse.const hn 4))).mono
      (Eventually.of_forall fun j => le_of_eq (by push_cast; ring_nf))
  have hsq : Coarse nS (fun j => Real.sqrt (2*ZsS j)) := Coarse.sqrt' hn ((Coarse.const hn 2).mul hn hZs)
  have a1 : Negl nS (fun j => 6*((2*iS j+4:ℕ):ℝ)*(C0S j*(Real.sqrt (2*ZsS j)*Real.sqrt (TS j*CdS j)*TS j+
      TS j*(TS j*CdS j)))) :=
    (((h1.mul_coarse hn hsq).add hn h2).mul_coarse hn (hI.mul hn hC0)).mono
      (Eventually.of_forall fun j => le_of_eq (by ring_nf))
  have a2 : Negl nS (fun j => 3*(6*((2*iS j+4:ℕ):ℝ))*(∫ t in TS j..nS j*rS j,g0S j t)*ZsS j) :=
    (htail.mul_coarse hn (((Coarse.const hn 3).mul hn hI).mul hn hZs)).mono
      (Eventually.of_forall fun j => le_of_eq (by ring_nf))
  have a3 : Negl nS (fun j => 6*((2*iS j+4:ℕ):ℝ)*(∫ t in (0)..TS j,g0S j t)*(sS j*ZsS j+ZdS j)*(TS j/nS j)) :=
    (hTn.mul_coarse hn ((hI.mul hn hhead).mul hn ((hs.mul hn hZs).add hn hZd))).mono
      (Eventually.of_forall fun j => le_of_eq (by ring_nf))
  have hb' : Coarse nS (fun j => |b0S j|) := hb.mono (Eventually.of_forall fun j => by rw [abs_abs])
  refine (((a1.add hn a2).add hn a3).mul_coarse hn hb').mono
    (Eventually.of_forall fun j => le_of_eq ?_)
  rw [newErr_eq _ _ _ _ _ _ _ _ _ _ _ (hZs0 j)]
  congr 1; ring

/-- `∫_a^b(1+t)^{-14/13}=13((1+a)^{-1/13}-(1+b)^{-1/13})`. -/
theorem int_decay1413 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ t in a..b,(1+t)^(-((14:ℝ)/13)) = 13*((1+a)^(-((1:ℝ)/13))-(1+b)^(-((1:ℝ)/13))) := by
  rw [intervalIntegral.integral_comp_add_left (fun x => x^(-((14:ℝ)/13))) 1]
  rw [integral_rpow (Or.inr ⟨by norm_num,?_⟩)]
  · norm_num; ring
  · intro h
    rcases Set.mem_uIcc.1 h with h|h <;> linarith [h.1,h.2]

theorem int_decay_tail {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ ∫ t in a..b,(1+t)^(-((14:ℝ)/13)) ∧ ∫ t in a..b,(1+t)^(-((14:ℝ)/13)) ≤ 13*(1+a)^(-((1:ℝ)/13)) := by
  rw [int_decay1413 ha (ha.trans hab)]
  have h1 : (1+b)^(-((1:ℝ)/13)) ≤ (1+a)^(-((1:ℝ)/13)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have h0 : 0 ≤ (1+b)^(-((1:ℝ)/13)) := Real.rpow_nonneg (by linarith) _
  constructor <;> nlinarith

/-- The concrete inputs at the cut `T=U_*=n^{1/10000}` with `C_d≤Kn^{-1/2}`. -/
theorem negl_cut_inputs (hn : Tendsto nS atTop atTop) (KS CdS : ℕ → ℝ) (hK : Coarse nS KS)
    (hCd0 : ∀ j,0 ≤ CdS j) (hCd : ∀ j,CdS j ≤ KS j*(nS j:ℝ)^(-((1:ℝ)/2))) :
    Negl nS (fun j => Real.sqrt (EulerSum.Ustar (nS j)*CdS j)*EulerSum.Ustar (nS j)) ∧
    Negl nS (fun j => EulerSum.Ustar (nS j)*(EulerSum.Ustar (nS j)*CdS j)) ∧
    Negl nS (fun j => EulerSum.Ustar (nS j)/nS j) := by
  have hKa : Coarse nS (fun j => |KS j|) := hK.mono (Eventually.of_forall fun j => by rw [abs_abs])
  refine ⟨?_,?_,?_⟩
  · refine ((negl_rpow (nS:=nS) ((1:ℝ)/4-3/20000) (by norm_num)).mul_coarse hn (Coarse.sqrt' hn hKa)).mono ?_
    filter_upwards [npos_eventually hn] with j h1
    have n0 : (0:ℝ) < nS j := by linarith
    unfold EulerSum.Ustar
    have U0 : (0:ℝ) ≤ (nS j:ℝ)^((1:ℝ)/10000) := by positivity
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    have c1 : (nS j:ℝ)^((1:ℝ)/10000)*CdS j ≤ |KS j| *(nS j:ℝ)^((1:ℝ)/10000-1/2) := by
      have := mul_le_mul_of_nonneg_left (hCd j) U0
      refine this.trans ?_
      rw [show (1:ℝ)/10000-1/2 = 1/10000+(-(1/2)) by norm_num,Real.rpow_add n0]
      have k1 : KS j*(nS j:ℝ)^(-((1:ℝ)/2)) ≤ |KS j| *(nS j:ℝ)^(-((1:ℝ)/2)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg n0.le _)
      have k2 := mul_le_mul_of_nonneg_left k1 U0
      linarith [show (nS j:ℝ)^((1:ℝ)/10000)*(|KS j| *(nS j:ℝ)^(-((1:ℝ)/2))) =
        |KS j| *((nS j:ℝ)^((1:ℝ)/10000)*(nS j:ℝ)^(-(1/2:ℝ))) by ring]
    have s1 := Real.sqrt_le_sqrt c1
    rw [Real.sqrt_mul (abs_nonneg _),Real.sqrt_eq_rpow ((nS j:ℝ)^((1:ℝ)/10000-1/2)),
      ← Real.rpow_mul n0.le] at s1
    have e : (nS j:ℝ)^(((1:ℝ)/10000-1/2)*(1/2))*(nS j:ℝ)^((1:ℝ)/10000) = (nS j:ℝ)^(-((1:ℝ)/4-3/20000)) := by
      rw [← Real.rpow_add n0]; norm_num
    calc Real.sqrt ((nS j:ℝ)^((1:ℝ)/10000)*CdS j)*(nS j:ℝ)^((1:ℝ)/10000)
        ≤ Real.sqrt |KS j| *(nS j:ℝ)^(((1:ℝ)/10000-1/2)*(1/2))*(nS j:ℝ)^((1:ℝ)/10000) :=
          mul_le_mul_of_nonneg_right s1 U0
      _ = (nS j:ℝ)^(-((1:ℝ)/4-3/20000))*Real.sqrt |KS j| := by rw [mul_assoc,e]; ring
  · refine ((negl_rpow (nS:=nS) ((1:ℝ)/2-2/10000) (by norm_num)).mul_coarse hn hKa).mono ?_
    filter_upwards [npos_eventually hn] with j h1
    have n0 : (0:ℝ) < nS j := by linarith
    unfold EulerSum.Ustar
    have U0 : (0:ℝ) ≤ (nS j:ℝ)^((1:ℝ)/10000) := by positivity
    rw [abs_of_nonneg (by have := hCd0 j; positivity),abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left (hCd j) (mul_nonneg U0 U0)
    have e : (nS j:ℝ)^((1:ℝ)/10000)*(nS j:ℝ)^((1:ℝ)/10000)*(nS j:ℝ)^(-((1:ℝ)/2)) =
        (nS j:ℝ)^(-((1:ℝ)/2-2/10000)) := by rw [← Real.rpow_add n0,← Real.rpow_add n0]; norm_num
    have hk : KS j ≤ |KS j| := le_abs_self _
    have p0 : (0:ℝ) ≤ (nS j:ℝ)^(-((1:ℝ)/2-2/10000)) := by positivity
    calc (nS j:ℝ)^((1:ℝ)/10000)*((nS j:ℝ)^((1:ℝ)/10000)*CdS j)
        ≤ (nS j:ℝ)^((1:ℝ)/10000)*(nS j:ℝ)^((1:ℝ)/10000)*(KS j*(nS j:ℝ)^(-((1:ℝ)/2))) := by nlinarith
      _ = (nS j:ℝ)^(-((1:ℝ)/2-2/10000))*KS j := by rw [← e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk p0
  · refine (negl_rpow (nS:=nS) (1-(1:ℝ)/10000) (by norm_num)).mono ?_
    filter_upwards [npos_eventually hn] with j h1
    have n0 : (0:ℝ) < nS j := by linarith
    unfold EulerSum.Ustar
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    refine le_of_eq ?_
    rw [div_eq_mul_inv,← Real.rpow_neg_one,← Real.rpow_add n0]; norm_num

/-- The kernel tail at the cut `U_*` for the majorant `g_0=c(1+t)^{-14/13}`. -/
theorem negl_cut_tail (hn : Tendsto nS atTop atTop) (cS NS : ℕ → ℝ) (hc : Coarse nS cS)
    (hN : ∀ j,EulerSum.Ustar (nS j) ≤ NS j) :
    Negl nS (fun j => ∫ t in EulerSum.Ustar (nS j)..NS j,cS j*(1+t)^(-((14:ℝ)/13))) ∧
    Coarse nS (fun j => ∫ t in (0)..EulerSum.Ustar (nS j),cS j*(1+t)^(-((14:ℝ)/13))) := by
  have hca : Coarse nS (fun j => |cS j|) := hc.mono (Eventually.of_forall fun j => by rw [abs_abs])
  have U0 : ∀ j,0 ≤ EulerSum.Ustar (nS j) := fun j => by unfold EulerSum.Ustar; positivity
  constructor
  · refine ((negl_rpow (nS:=nS) ((1:ℝ)/130000) (by norm_num)).mul_coarse hn
      ((Coarse.const hn 13).mul hn hca)).mono ?_
    filter_upwards [npos_eventually hn] with j h1
    have n0 : (0:ℝ) < nS j := by linarith
    rw [intervalIntegral.integral_const_mul,abs_mul]
    obtain ⟨i0,i1⟩ := int_decay_tail (U0 j) (hN j)
    rw [abs_of_nonneg i0]
    have u : (1+EulerSum.Ustar (nS j))^(-((1:ℝ)/13)) ≤ (nS j:ℝ)^(-((1:ℝ)/130000)) := by
      have : (1+EulerSum.Ustar (nS j))^(-((1:ℝ)/13)) ≤ (EulerSum.Ustar (nS j))^(-((1:ℝ)/13)) :=
        Real.rpow_le_rpow_of_nonpos (by unfold EulerSum.Ustar; positivity) (by linarith) (by norm_num)
      refine this.trans (le_of_eq ?_)
      unfold EulerSum.Ustar; rw [← Real.rpow_mul n0.le]; norm_num
    have p : 0 ≤ (nS j:ℝ)^(-((1:ℝ)/130000)) := by positivity
    rw [abs_of_nonneg (show (0:ℝ) ≤ (nS j:ℝ)^(-((1:ℝ)/130000))*(13*|cS j|) by positivity)]
    calc |cS j| *∫ t in EulerSum.Ustar (nS j)..NS j,(1+t)^(-((14:ℝ)/13))
        ≤ |cS j| *(13*(nS j:ℝ)^(-((1:ℝ)/130000))) :=
          mul_le_mul_of_nonneg_left (i1.trans (by nlinarith)) (abs_nonneg _)
      _ = _ := by ring
  · refine ((Coarse.const hn 13).mul hn hca).mono (Eventually.of_forall fun j => ?_)
    rw [intervalIntegral.integral_const_mul,abs_mul,abs_mul]
    obtain ⟨i0,i1⟩ := int_decay_tail le_rfl (U0 j)
    rw [abs_of_nonneg i0,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 13),abs_abs]
    have : 13*(1+0:ℝ)^(-((1:ℝ)/13)) = 13 := by norm_num
    rw [this] at i1
    have := mul_le_mul_of_nonneg_left i1 (abs_nonneg (cS j))
    linarith

end
end SlabHeat3D
