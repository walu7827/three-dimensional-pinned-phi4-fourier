import SlabHeat3D.M4DescNegl

/-!
# M4: the insertion error of le:gr-identities, second line, is negligible

growing.tex, proof of le:gr-identities: "Below `U_*`, a term with `l'≥1` insertions in the
current interval gains `U_*/n`". In `desc_rec` these are the terms
`∑_{m<l}|b_0|e^{b_0B}insB(…,m+1,…)` (the weight `ε^2t` of the insertions, `ins_desc_slab`).
`insB_le` bounds one term uniformly in `m≤l`; `negl_insSum`: along a sequence with the degree,
decay constant, `B`, `b_0`, `X` and `l(1+(d+3)S_a)^l` coarse and `An^{9/20}` negligible, the sum
is negligible (the new-leg part is `b_0n^{-1/13}`·coarse, the old-leg part `An^{9/20}`·coarse).
-/

namespace SlabHeat3D
open Filter Finset
noncomputable section

/-- One insertion term, uniformly in `m≤l`. -/
theorem insB_le (ν : ℝ) {n d m l : ℕ} {Sa C κ1 X Xb N A Ab B : ℝ} (hn : 1 ≤ (n:ℝ)) (hC : 0<C)
    (hSa : 0 ≤ Sa) (hκ : 0 ≤ κ1) (hX : 0 ≤ X) (hXb : X ≤ Xb) (hA : 0 ≤ A) (hAb : A ≤ Ab)
    (hN : 0 ≤ N) (hNB : N ≤ n*B) (hB : 0 ≤ B) (hml : m ≤ l) :
    insB ν n d m Sa C κ1 X N A B ≤
      ((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2)*(Real.sqrt (physRowConst ν)*
        ((1+((d+3:ℕ):ℝ)*Sa)^l*(κ1*(Real.sqrt (physRowConst ν^3)*EulerSum.mixedCost44 ν C*Xb)*
          (13/12*((n:ℝ)^((12:ℝ)/13)*(1+B)))+
          Real.sqrt (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*(5*(1+B)))*
            (Ab*(n:ℝ)^((9:ℝ)/20))))) := by
  set P := physRowConst ν
  have P0 : 0 ≤ P := physRowConst_nonneg ν
  set M := EulerSum.mixedCost44 ν C
  have M0 : 0 ≤ M := (EulerSum.mixed_cost_pos (ν:=ν) hC).le
  have n0 : (0:ℝ) ≤ n := by linarith
  unfold insB
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) (by positivity)
  have w0 : 0 ≤ ((d+3:ℕ):ℝ)*Sa := by positivity
  have hw : (((d+3:ℕ):ℝ)*Sa)^m ≤ (1+((d+3:ℕ):ℝ)*Sa)^l :=
    (pow_le_pow_left₀ w0 (by linarith) m).trans (pow_le_pow_right₀ (by linarith) hml)
  have hN' : (1+N)^((12:ℝ)/13) ≤ (n:ℝ)^((12:ℝ)/13)*(1+B) := by
    have h1 : 1+N ≤ (n:ℝ)*(1+B) := by nlinarith
    have h2 := Real.rpow_le_rpow (by linarith) h1 (show (0:ℝ) ≤ 12/13 by norm_num)
    rw [Real.mul_rpow n0 (by linarith)] at h2
    have h3 : (1+B)^((12:ℝ)/13) ≤ 1+B := Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have t1 : κ1*(Real.sqrt (P^3)*M*X)*(13/12*(1+N)^((12:ℝ)/13)) ≤
      κ1*(Real.sqrt (P^3)*M*Xb)*(13/12*((n:ℝ)^((12:ℝ)/13)*(1+B))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXb (mul_nonneg (Real.sqrt_nonneg _) M0)) hκ)
      (mul_le_mul_of_nonneg_left hN' (by norm_num))
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
      (mul_nonneg hκ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) M0) (hX.trans hXb)))
  have t2 : Real.sqrt (2*(P*P)*(13*M)*(A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10)))) ≤
      Real.sqrt (2*(P*P)*(13*M)*(5*(1+B)))*(Ab*(n:ℝ)^((9:ℝ)/20)) := by
    have e' : Real.sqrt (2*(P*P)*(13*M)*(A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10)))) =
        Real.sqrt (2*(P*P)*(13*M)*(5*(1+B)))*(A*(n:ℝ)^((9:ℝ)/20)) := by
      have := sqrt_T1 (P:=1) (M:=(P*P)*M) (B:=B) (A:=A) (n:=n) (by positivity) hA n0
      convert this using 2 <;> ring_nf
    rw [e']
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAb (by positivity)) (Real.sqrt_nonneg _)
  have s0 : 0 ≤ κ1*(Real.sqrt (P^3)*M*X)*(13/12*(1+N)^((12:ℝ)/13))+
      Real.sqrt (2*(P*P)*(13*M)*(A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10)))) :=
    add_nonneg (mul_nonneg (mul_nonneg hκ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) M0) hX))
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))) (Real.sqrt_nonneg _)
  exact mul_le_mul hw (add_le_add t1 t2) s0 (by positivity)

variable {nS : ℕ → ℕ}

/-- **The insertion error of the second line is negligible.** -/
theorem negl_insSum (hn : Tendsto nS atTop atTop) (ν : ℝ) (CS BS b0S XS AS SaS rS : ℕ → ℝ)
    (dS lS : ℕ → ℕ) (Xf Af : ℕ → ℕ → ℝ) (hd : Coarse nS (fun j => (dS j:ℝ)))
    (hC0 : ∀ j,0<CS j) (hC : Coarse nS CS) (hB0 : ∀ j,0 ≤ BS j) (hB : Coarse nS BS)
    (hb0 : ∀ j,0 ≤ b0S j) (hb : Coarse nS b0S) (he : Coarse nS (fun j => Real.exp (b0S j*BS j)))
    (hX : Coarse nS XS) (hXf : ∀ j l',0 ≤ Xf j l' ∧ Xf j l' ≤ XS j)
    (hAf : ∀ j l',0 ≤ Af j l' ∧ Af j l' ≤ AS j) (hA : Negl nS (fun j => AS j*(nS j:ℝ)^((9:ℝ)/20)))
    (hSa : ∀ j,0 ≤ SaS j) (hW : Coarse nS (fun j => (lS j:ℝ)*(1+((dS j+3:ℕ):ℝ)*SaS j)^(lS j)))
    (hr0 : ∀ j,0 ≤ rS j) (hrB : ∀ j,rS j ≤ BS j) :
    Negl nS (fun j => ∑ m ∈ range (lS j),|b0S j| *Real.exp (b0S j*BS j)*
      insB ν (nS j) (dS j) (m+1) (SaS j) (CS j) (b0S j/nS j) (Xf j (lS j-(m+1))) (nS j*rS j)
        (Af j (lS j-(m+1))) (BS j)) := by
  set P := physRowConst ν
  have P0 : 0 ≤ P := physRowConst_nonneg ν
  set Mx := fun j => EulerSum.mixedCost44 ν (CS j)
  have hM : Coarse nS Mx := coarse_mixed hn ν hC0 hC
  have hM0 : ∀ j,0 ≤ Mx j := fun j => (EulerSum.mixed_cost_pos (ν:=ν) (hC0 j)).le
  have hF := coarse_degPoly hn hd
  set I1 := fun j => b0S j/nS j*(Real.sqrt (P^3)*Mx j*XS j)*(13/12*((nS j:ℝ)^((12:ℝ)/13)*(1+BS j)))
  set I2 := fun j => Real.sqrt (2*(P*P)*(13*Mx j)*(5*(1+BS j)))*(AS j*(nS j:ℝ)^((9:ℝ)/20))
  have n1 : Negl nS I1 := by
    have h := (negl_rpow (nS:=nS) ((1:ℝ)/13) (by norm_num)).mul_coarse hn
      ((hb.mul hn ((Coarse.const hn (Real.sqrt (P^3))).mul hn hM |>.mul hn hX)).mul hn
        ((Coarse.const hn (13/12)).mul hn ((Coarse.const hn 1).add hn hB)))
    refine h.mono ?_
    filter_upwards [npos_eventually hn] with j h1
    refine le_of_eq (congrArg _ ?_)
    have n0 : (0:ℝ) < nS j := by linarith
    have e : (nS j:ℝ)^((12:ℝ)/13) = (nS j:ℝ)*(nS j:ℝ)^(-((1:ℝ)/13)) := by
      rw [show ((12:ℝ)/13) = 1+(-((1:ℝ)/13)) by norm_num,Real.rpow_add n0,Real.rpow_one]
    simp only [I1]; rw [e]; field_simp
  have hsq : Coarse nS (fun j => Real.sqrt (2*(P*P)*(13*Mx j)*(5*(1+BS j)))) :=
    Coarse.sqrt' hn ((((Coarse.const hn (2*(P*P))).mul hn ((Coarse.const hn 13).mul hn hM)).mul hn
      ((Coarse.const hn 5).mul hn ((Coarse.const hn 1).add hn hB))).mono
      (Eventually.of_forall fun j => le_of_eq (by ring_nf)))
  have n2 : Negl nS I2 := (hA.mul_coarse hn hsq).mono
    (Eventually.of_forall fun j => le_of_eq (by simp only [I2]; ring_nf))
  have hcoef : Coarse nS (fun j => (lS j:ℝ)*(1+((dS j+3:ℕ):ℝ)*SaS j)^(lS j)*|b0S j| *Real.exp (b0S j*BS j)*
      ((((dS j+3).factorial:ℝ)/((dS j+1).factorial:ℝ))*((dS j:ℝ)+1)^2)*Real.sqrt P) :=
    ((((hW.mul hn (hb.mono (Eventually.of_forall fun j => by rw [abs_abs]))).mul hn he).mul hn hF).mul hn
      (Coarse.const hn _))
  refine (((n1.add hn n2).mul_coarse hn hcoef)).mono ?_
  filter_upwards [npos_eventually hn] with j h1
  set W := (1+((dS j+3:ℕ):ℝ)*SaS j)^(lS j)
  set F := (((dS j+3).factorial:ℝ)/((dS j+1).factorial:ℝ))*((dS j:ℝ)+1)^2
  have F0 : 0 ≤ F := by positivity
  have W0 : 0 ≤ W := by have := hSa j; positivity
  have e0 : 0 ≤ |b0S j| *Real.exp (b0S j*BS j) := by positivity
  have I10 : 0 ≤ I1 j := by
    have := hb0 j; have := hB0 j; have := hM0 j
    have x0 : 0 ≤ XS j := (hXf j 0).1.trans (hXf j 0).2
    simp only [I1]; positivity
  have I20 : 0 ≤ I2 j := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg ((hAf j 0).1.trans (hAf j 0).2) (by positivity))
  have term : ∀ m ∈ range (lS j),|b0S j| *Real.exp (b0S j*BS j)*
      insB ν (nS j) (dS j) (m+1) (SaS j) (CS j) (b0S j/nS j) (Xf j (lS j-(m+1))) (nS j*rS j)
        (Af j (lS j-(m+1))) (BS j) ≤ |b0S j| *Real.exp (b0S j*BS j)*(F*(Real.sqrt P*(W*(I1 j+I2 j)))) := by
    intro m hm
    refine mul_le_mul_of_nonneg_left ?_ e0
    have hml : m+1 ≤ lS j := Finset.mem_range.1 hm
    have := insB_le ν (d:=dS j) (m:=m+1) (l:=lS j) (Sa:=SaS j) (C:=CS j) (κ1:=b0S j/nS j)
      (X:=Xf j (lS j-(m+1))) (Xb:=XS j) (A:=Af j (lS j-(m+1))) (Ab:=AS j) (B:=BS j) h1 (hC0 j) (hSa j)
      (div_nonneg (hb0 j) (by linarith))
      (hXf j (lS j-(m+1))).1 (hXf j (lS j-(m+1))).2 (hAf j (lS j-(m+1))).1 (hAf j (lS j-(m+1))).2
      (mul_nonneg (by linarith) (hr0 j))
      (mul_le_mul_of_nonneg_left (hrB j) (by linarith)) (hB0 j) hml
    refine this.trans (le_of_eq ?_)
    simp only [I1,I2,W,F,P,Mx]
  have tn : ∀ m ∈ range (lS j),0 ≤ |b0S j| *Real.exp (b0S j*BS j)*
      insB ν (nS j) (dS j) (m+1) (SaS j) (CS j) (b0S j/nS j) (Xf j (lS j-(m+1))) (nS j*rS j)
        (Af j (lS j-(m+1))) (BS j) := by
    intro m _
    refine mul_nonneg e0 ?_
    unfold insB
    have w0 : (0:ℝ) ≤ ((dS j+3:ℕ):ℝ)*SaS j := mul_nonneg (by positivity) (hSa j)
    have x0 := (hXf j (lS j-(m+1))).1
    have k0 : (0:ℝ) ≤ b0S j/nS j := div_nonneg (hb0 j) (by linarith)
    have N0 : (0:ℝ) ≤ nS j*rS j := mul_nonneg (by linarith) (hr0 j)
    exact mul_nonneg F0 (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (pow_nonneg w0 _) (add_nonneg
      (mul_nonneg (mul_nonneg k0 (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hM0 j)) x0))
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))) (Real.sqrt_nonneg _))))
  rw [abs_of_nonneg (Finset.sum_nonneg tn)]
  refine (Finset.sum_le_sum term).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have c0 : 0 ≤ (lS j:ℝ)*W*|b0S j| *Real.exp (b0S j*BS j)*F*Real.sqrt P :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) W0) (abs_nonneg _))
      (Real.exp_pos _).le) F0) (Real.sqrt_nonneg _)
  rw [abs_of_nonneg (mul_nonneg (add_nonneg I10 I20) c0)]
  apply le_of_eq; ring

end
end SlabHeat3D
