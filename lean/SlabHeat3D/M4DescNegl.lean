import SlabHeat3D.M4RiseId
import SlabHeat3D.M4RiseQuant
import SlabHeat3D.M4DegSmall
import SlabHeat3D.M4ReadNegl

/-!
# M4: the old-leg error of le:gr-identities, second line, is negligible

growing.tex, proof of le:gr-identities: "With two old legs it is the time-square average …
which costs `[n^{-1}∫_0^{B_*n}(1+t+h)^{-1/10}dt]^{1/2}≤C\sqrt{1+B_*}n^{-1/20}`" and "a descent
containing an old leg is read first through that pair". In `desc_rec` this is `|b_0|oldB`.
`negl_oldB`: along a sequence, with the degree, decay constant, `B`, `b_0`, `X` coarse, the
two-leg constant `A` with `An^{9/20}` negligible (the recursion gives `A≤n^{-1/2}`·coarse,
`twoA_le`), the row radius `R≤n^{1/20}`, and the near-time tail `U e^{Uκ}e^{-μR/2}` and the delay
`(1+U)^{-1/13}` negligible, `|b_0|oldB` is negligible.
-/

namespace SlabHeat3D
open Filter
noncomputable section

variable {nS : ℕ → ℕ}

theorem Coarse.sqrt' (hn : Tendsto nS atTop atTop) {f : ℕ → ℝ} (hf : Coarse nS f) :
    Coarse nS (fun j => Real.sqrt (f j)) := by
  refine ((Coarse.const hn 1).add hn (hf.mono (Eventually.of_forall fun j => by rw [abs_abs]))).mono (Eventually.of_forall fun j => ?_)
  rw [abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (by positivity)]
  rcases le_or_gt (f j) 0 with h|h
  · rw [Real.sqrt_eq_zero'.2 h]; positivity
  · have : Real.sqrt (f j) ≤ 1+f j := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    rw [abs_of_pos h]; exact this

theorem Negl.coarse (hn : Tendsto nS atTop atTop) {f : ℕ → ℝ} (hf : Negl nS f) : Coarse nS f := by
  intro c hc
  obtain ⟨c',hc',h⟩ := hf
  filter_upwards [h,npos_eventually hn] with j hj h1
  exact hj.trans ((Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)).trans (Real.one_le_rpow h1 hc.le))

theorem mixedCost_le_max {ν C : ℝ} : EulerSum.mixedCost44 ν C ≤ EulerSum.mixedCost44 ν 1*max 1 C := by
  have a := newLegCost_le (ν:=ν) C
  have b := momentumCost_le (ν:=ν) C
  have m1 : (1:ℝ) ≤ max 1 C := le_max_left _ _
  unfold EulerSum.mixedCost44
  refine max_le (a.trans ?_) (b.trans ?_)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

theorem coarse_mixed (hn : Tendsto nS atTop atTop) (ν : ℝ) {CS : ℕ → ℝ} (hC0 : ∀ j,0<CS j)
    (hC : Coarse nS CS) : Coarse nS (fun j => EulerSum.mixedCost44 ν (CS j)) := by
  refine ((Coarse.const hn (EulerSum.mixedCost44 ν 1)).mul hn ((Coarse.const hn 1).add hn hC)).mono
    (Eventually.of_forall fun j => ?_)
  have p := EulerSum.mixed_cost_pos (ν:=ν) (hC0 j)
  have p1 := EulerSum.mixed_cost_pos (ν:=ν) (zero_lt_one (α:=ℝ))
  rw [abs_of_pos p,abs_of_nonneg (by have := hC0 j; positivity)]
  refine mixedCost_le_max.trans (mul_le_mul_of_nonneg_left (max_le (by linarith [hC0 j]) (by linarith))
    p1.le)

theorem fact_ratio (d : ℕ) : (((d+3).factorial:ℝ)/((d+1).factorial:ℝ)) = ((d:ℝ)+2)*((d:ℝ)+3) := by
  have h : (d+3).factorial = (d+3)*((d+2)*(d+1).factorial) := by
    rw [show d+3 = (d+2)+1 by ring,Nat.factorial_succ,show d+2 = (d+1)+1 by ring,Nat.factorial_succ]
  have p : (0:ℝ) < (d+1).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [h]; push_cast; field_simp

theorem coarse_degPoly (hn : Tendsto nS atTop atTop) {dS : ℕ → ℕ} (hd : Coarse nS (fun j => (dS j:ℝ))) :
    Coarse nS (fun j => (((dS j+3).factorial:ℝ)/((dS j+1).factorial:ℝ))*((dS j:ℝ)+1)^2) := by
  have h := (((hd.add hn (Coarse.const hn 2)).mul hn (hd.add hn (Coarse.const hn 3))).mul hn
    ((hd.add hn (Coarse.const hn 1)).pow hn 2))
  refine h.mono (Eventually.of_forall fun j => le_of_eq ?_)
  simp only [fact_ratio]

theorem one_add_R_le {n : ℕ} {R : ℝ} (hn : 1 ≤ (n:ℝ)) (hR0 : 0 ≤ R) (hR : R ≤ (n:ℝ)^((1:ℝ)/20)) :
    (2*(1+R))^3 ≤ 64*(n:ℝ)^((9:ℝ)/20) := by
  have u1 : (1:ℝ) ≤ (n:ℝ)^((1:ℝ)/20) := Real.one_le_rpow hn (by norm_num)
  have h2 : 2*(1+R) ≤ 4*(n:ℝ)^((1:ℝ)/20) := by linarith
  have h3 := pow_le_pow_left₀ (by positivity) h2 3
  have e : (4*(n:ℝ)^((1:ℝ)/20))^3 = 64*(n:ℝ)^((3:ℝ)/20) := by
    rw [mul_pow,← Real.rpow_natCast ((n:ℝ)^((1:ℝ)/20)),← Real.rpow_mul (by linarith)]; norm_num
  have h4 : (n:ℝ)^((3:ℝ)/20) ≤ (n:ℝ)^((9:ℝ)/20) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  linarith

theorem sqrt_T1 {P M B A n : ℝ} (h : 0 ≤ P*(2*(P*P))*(13*M)*(5*(1+B))) (hA : 0 ≤ A) (hn : 0 ≤ n) :
    Real.sqrt (P*(2*(P*P))*(13*M)*(A^2*(5*(1+B)*n^((9:ℝ)/10)))) =
      Real.sqrt (P*(2*(P*P))*(13*M)*(5*(1+B)))*(A*n^((9:ℝ)/20)) := by
  have e : n^((9:ℝ)/10) = (n^((9:ℝ)/20))^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hn]; norm_num
  rw [e,show P*(2*(P*P))*(13*M)*(A^2*(5*(1+B)*(n^((9:ℝ)/20))^2)) =
    P*(2*(P*P))*(13*M)*(5*(1+B))*(A*n^((9:ℝ)/20))^2 by ring,Real.sqrt_mul h,
    Real.sqrt_sq (by positivity)]

/-- **The old-leg error of the second line is negligible.** -/
theorem negl_oldB (hn : Tendsto nS atTop atTop) (ν : ℝ) (CS RS US XS AS BS b0S : ℕ → ℝ) (dS : ℕ → ℕ)
    (Cl κ μ : ℝ) (hd : Coarse nS (fun j => (dS j:ℝ))) (hC0 : ∀ j,0<CS j) (hC : Coarse nS CS)
    (hX : Coarse nS XS) (hB0 : ∀ j,0 ≤ BS j) (hB : Coarse nS BS) (hb : Coarse nS b0S)
    (hCl : 0 ≤ Cl) (hμ : 0<μ) (hU0 : ∀ j,0 ≤ US j) (hX0 : ∀ j,0 ≤ XS j)
    (hA0 : ∀ j,0 ≤ AS j) (hA : Negl nS (fun j => AS j*(nS j:ℝ)^((9:ℝ)/20)))
    (hR0 : ∀ j,0 ≤ RS j) (hR : ∀ᶠ j in atTop,RS j ≤ (nS j:ℝ)^((1:ℝ)/20))
    (hU : Negl nS (fun j => US j*(Cl*Real.exp (US j*κ)*Real.exp (-(μ*RS j/2)))))
    (hdel : Negl nS (fun j => EulerSum.delay193 (US j))) :
    Negl nS (fun j => |b0S j| *oldB ν (nS j) (dS j) (CS j) (RS j) (US j) Cl κ μ (XS j) (AS j) (BS j)) := by
  set P := physRowConst ν
  have P0 : 0 ≤ P := physRowConst_nonneg ν
  set Mx := fun j => EulerSum.mixedCost44 ν (CS j)
  have hM : Coarse nS Mx := coarse_mixed hn ν hC0 hC
  have hM0 : ∀ j,0 ≤ Mx j := fun j => (EulerSum.mixed_cost_pos (ν:=ν) (hC0 j)).le
  have hF := coarse_degPoly hn hd
  -- the three terms
  set T1 := fun j => Real.sqrt (P*(2*(P*P))*(13*Mx j)*(5*(1+BS j)))*(AS j*(nS j:ℝ)^((9:ℝ)/20))
  set T2a := fun j => Real.sqrt P*(P*2*(Mx j*13*(Real.exp 1*8)))*(8*(AS j*(nS j:ℝ)^((9:ℝ)/20)))
  set T2b := fun j => Real.sqrt P*(P*2*((2*(1+2/μ))^3))*(AS j*(US j*(Cl*Real.exp (US j*κ)*Real.exp (-(μ*RS j/2)))))
  set T3 := fun j => Real.sqrt P*(Real.sqrt (P^3)*Mx j*XS j*(13*EulerSum.delay193 (US j)))
  have hsq : Coarse nS (fun j => Real.sqrt (P*(2*(P*P))*(13*Mx j)*(5*(1+BS j)))) :=
    Coarse.sqrt' hn ((((Coarse.const hn (P*(2*(P*P)))).mul hn ((Coarse.const hn 13).mul hn hM)).mul hn
      ((Coarse.const hn 5).mul hn ((Coarse.const hn 1).add hn hB))).mono
      (Eventually.of_forall fun j => le_of_eq (by ring_nf)))
  have n1 : Negl nS T1 := (hA.mul_coarse hn hsq).mono
    (Eventually.of_forall fun j => le_of_eq (by simp only [T1]; ring_nf))
  have n2a : Negl nS T2a := ((hA.mul_coarse hn (Coarse.const hn 8)).mul_coarse hn
      (((Coarse.const hn (Real.sqrt P*(P*2))).mul hn hM).mul hn (Coarse.const hn (13*(Real.exp 1*8))))).mono
    (Eventually.of_forall fun j => le_of_eq (by simp only [T2a]; ring_nf))
  have hAc : Coarse nS AS := (hA.coarse hn).mono (by
    filter_upwards [npos_eventually hn] with j h1
    have : (1:ℝ) ≤ (nS j:ℝ)^((9:ℝ)/20) := Real.one_le_rpow h1 (by norm_num)
    rw [abs_of_nonneg (hA0 j),abs_of_nonneg (by have := hA0 j; positivity)]
    nlinarith [hA0 j])
  have n2b : Negl nS T2b := ((hU.mul_coarse hn hAc).mul_coarse hn (Coarse.const hn (Real.sqrt P*(P*2*((2*(1+2/μ))^3))))).mono
    (Eventually.of_forall fun j => le_of_eq (by simp only [T2b]; ring_nf))
  have nS' : Negl nS (fun j => T1 j+T2a j+T2b j+T3 j) :=
    ((n1.add hn n2a).add hn n2b).add hn (hdel.mul_coarse hn (((Coarse.const hn (Real.sqrt P*(Real.sqrt (P^3)*13))).mul hn hM).mul hn hX)
      |>.mono (Eventually.of_forall fun j => le_of_eq (by simp only [T3]; ring_nf)))
  refine ((nS'.mul_coarse hn hF).mul_coarse hn (hb.mono (Eventually.of_forall fun j => by rw [abs_abs]))).mono ?_
  filter_upwards [npos_eventually hn,hR] with j h1 hRj
  have A0 := hA0 j
  have M0 := hM0 j
  have Rb := one_add_R_le h1 (hR0 j) hRj
  have br : brk (nS j) 0 ≤ 2 := by
    unfold brk; simp only [add_zero,Real.one_rpow]
    have : (nS j:ℝ)^(-((1:ℝ)/20)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    linarith
  have br0 : 0 ≤ brk (nS j) 0 := brk_nonneg _ le_rfl
  have F0 : 0 ≤ (((dS j+3).factorial:ℝ)/((dS j+1).factorial:ℝ))*((dS j:ℝ)+1)^2 := by positivity
  have c0 : 0 ≤ Cl*Real.exp (US j*κ)*Real.exp (-(μ*RS j/2)) := by positivity
  have mu0 : 0 ≤ (2*(1+2/μ))^3 := by have := hμ.le; positivity
  have nn : (0:ℝ) ≤ (nS j:ℝ)^((9:ℝ)/20) := by positivity
  have hP3 : 0 ≤ P*(2*(P*P))*(13*Mx j)*(5*(1+BS j)) := by have := hB0 j; positivity
  have key : oldB ν (nS j) (dS j) (CS j) (RS j) (US j) Cl κ μ (XS j) (AS j) (BS j) ≤
      (((dS j+3).factorial:ℝ)/((dS j+1).factorial:ℝ))*((dS j:ℝ)+1)^2*(T1 j+T2a j+T2b j+T3 j) := by
    unfold oldB
    rw [show physRowConst ν = P from rfl]
    rw [show EulerSum.mixedCost44 ν (CS j) = Mx j from rfl]
    refine mul_le_mul_of_nonneg_left ?_ F0
    have s1 : Real.sqrt (P*(2*(P*P)*(13*Mx j)*(AS j^2*(5*(1+BS j)*(nS j:ℝ)^((9:ℝ)/10))))) = T1 j := by
      rw [show P*(2*(P*P)*(13*Mx j)*(AS j^2*(5*(1+BS j)*(nS j:ℝ)^((9:ℝ)/10)))) =
        P*(2*(P*P))*(13*Mx j)*(AS j^2*(5*(1+BS j)*(nS j:ℝ)^((9:ℝ)/10))) by ring]
      exact sqrt_T1 hP3 A0 (Nat.cast_nonneg _)
    rw [s1]
    set q := Real.sqrt P*P*AS j*Mx j*13*Real.exp 1
    have q0 : 0 ≤ q := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) P0) A0) M0)
      (by norm_num : (0:ℝ) ≤ 13)) (Real.exp_pos _).le
    have ta : Real.sqrt P*(P*(AS j*brk (nS j) 0)*(Mx j*13*(Real.exp 1*(2*(1+RS j))^3))) ≤ T2a j := by
      have e1 : Real.sqrt P*(P*(AS j*brk (nS j) 0)*(Mx j*13*(Real.exp 1*(2*(1+RS j))^3))) =
          q*(brk (nS j) 0*(2*(1+RS j))^3) := by simp only [q]; ring
      have e2 : T2a j = q*(2*(64*(nS j:ℝ)^((9:ℝ)/20))) := by simp only [T2a,q]; ring
      rw [e1,e2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul br Rb (pow_nonneg (by linarith [hR0 j]) 3) (by norm_num)) q0
    set q' := Real.sqrt P*P*AS j*(US j*(Cl*Real.exp (US j*κ)*Real.exp (-(μ*RS j/2))))*(2*(1+2/μ))^3
    have q'0 : 0 ≤ q' := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) P0) A0)
      (mul_nonneg (hU0 j) c0)) mu0
    have tb : Real.sqrt P*(P*(AS j*brk (nS j) 0)*(US j*(Cl*Real.exp (US j*κ)*Real.exp (-(μ*RS j/2))*
        (2*(1+2/μ))^3))) ≤ T2b j := by
      have e1 : Real.sqrt P*(P*(AS j*brk (nS j) 0)*(US j*(Cl*Real.exp (US j*κ)*Real.exp (-(μ*RS j/2))*
          (2*(1+2/μ))^3))) = q'*brk (nS j) 0 := by simp only [q']; ring
      have e2 : T2b j = q'*2 := by simp only [T2b,q']; ring
      rw [e1,e2]; exact mul_le_mul_of_nonneg_left br q'0
    have e3 : ∀ X Y Z W : ℝ,Real.sqrt P*(X*(Y+Z)+W) = Real.sqrt P*(X*Y)+Real.sqrt P*(X*Z)+Real.sqrt P*W :=
      fun X Y Z W => by ring
    rw [e3]
    have : Real.sqrt P*(Real.sqrt (P^3)*Mx j*XS j*(13*EulerSum.delay193 (US j))) = T3 j := rfl
    linarith
  have del0 : (0:ℝ) ≤ EulerSum.delay193 (US j) := (EulerSum.delay193_pos (hU0 j)).le
  have R3 : (0:ℝ) ≤ (2*(1+RS j))^3 := pow_nonneg (by linarith [hR0 j]) 3
  have o0 : 0 ≤ oldB ν (nS j) (dS j) (CS j) (RS j) (US j) Cl κ μ (XS j) (AS j) (BS j) := by
    unfold oldB
    refine mul_nonneg F0 (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg
      (mul_nonneg (mul_nonneg P0 (mul_nonneg A0 br0)) (add_nonneg (mul_nonneg (mul_nonneg M0 (by norm_num : (0:ℝ) ≤ 13))
        (mul_nonneg (Real.exp_pos _).le R3)) (mul_nonneg (hU0 j) (mul_nonneg c0 mu0))))
      (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) M0) (hX0 j)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 13) del0)))))
  have S0 : 0 ≤ T1 j+T2a j+T2b j+T3 j := by
    have a1 : 0 ≤ T1 j := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg A0 nn)
    have a2 : 0 ≤ T2a j := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg P0 (by norm_num : (0:ℝ) ≤ 2))
      (mul_nonneg (mul_nonneg M0 (by norm_num : (0:ℝ) ≤ 13)) (by positivity)))) (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (mul_nonneg A0 nn))
    have a3 : 0 ≤ T2b j := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg P0 (by norm_num : (0:ℝ) ≤ 2)) mu0))
      (mul_nonneg A0 (mul_nonneg (hU0 j) c0))
    have a4 : 0 ≤ T3 j := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) M0) (hX0 j))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 13) del0))
    linarith
  rw [abs_mul,abs_abs,abs_of_nonneg o0,abs_mul,abs_mul,abs_of_nonneg S0,abs_of_nonneg F0,abs_abs]
  have := mul_le_mul_of_nonneg_left key (abs_nonneg (b0S j))
  linarith

end
end SlabHeat3D
