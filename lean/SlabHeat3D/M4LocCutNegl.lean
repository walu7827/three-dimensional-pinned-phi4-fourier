import SlabHeat3D.M4KerIntNegl

/-!
# M4: the locality cut of the descent error

`negl_descE` cuts the propagated reading at distance `R\le n^{1/20}` and pays
`U_*C_le^{U_*κ}e^{-μR/2}` (`hUl`). With `R=n^{1/20}` and `U_*=n^{1/10000}`, eventually
`κU_*\le x:=μn^{1/20}/4`, so the cost is `\le nC_le^{-x}`, and `n^2C_le^{-x}=C_l(4/μ)^{40}x^{40}e^{-x}\to0`:
the cut is negligible (`negl_locCut`).
-/

namespace SlabHeat3D
open Filter Topology EulerSum

variable {nS : ℕ → ℕ}

theorem negl_locCut (hn : Tendsto nS atTop atTop) {Cl κ μ : ℝ} (hCl : 0 ≤ Cl) (hκ : 0 ≤ κ) (hμ : 0<μ) :
    Negl nS (fun j => Ustar (nS j)*(Cl*Real.exp (Ustar (nS j)*κ)*Real.exp (-(μ*(nS j:ℝ)^((1:ℝ)/20)/2)))) := by
  refine ⟨1,one_pos,?_⟩
  have hN : Tendsto (fun j => (nS j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  set x := fun j => μ*(nS j:ℝ)^((1:ℝ)/20)/4
  have hx : Tendsto x atTop atTop := by
    have := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp hN
    exact (this.const_mul_atTop hμ).atTop_div_const (by norm_num)
  set K := Cl*(4/μ)^(40:ℕ)+1
  have hK : 0<K := by positivity
  have t := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 40).comp hx
  have hev := t.eventually (gt_mem_nhds (show (0:ℝ) < 1/K by positivity))
  have hr : Tendsto (fun j => (nS j:ℝ)^((1:ℝ)/20-1/10000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hN
  filter_upwards [hev,hr.eventually_ge_atTop (4*κ/μ),npos_eventually hn] with j h1 h2 h3
  have n0 : (0:ℝ) < nS j := by linarith
  simp only [Function.comp_apply] at h1
  set N := (nS j:ℝ)
  have hU : Ustar (nS j)=N^((1:ℝ)/10000) := rfl
  have hUN : Ustar (nS j) ≤ N := by
    rw [hU]; calc N^((1:ℝ)/10000) ≤ N^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le h3 (by norm_num)
      _ = N := Real.rpow_one N
  have hU0 : 0 ≤ Ustar (nS j) := Ustar_nonneg _
  -- `κU_*\le x`
  have hkx : Ustar (nS j)*κ ≤ x j := by
    have e : N^((1:ℝ)/20)=N^((1:ℝ)/20-1/10000)*N^((1:ℝ)/10000) := by
      rw [← Real.rpow_add n0]; norm_num
    have : 4*κ/μ*N^((1:ℝ)/10000) ≤ N^((1:ℝ)/20-1/10000)*N^((1:ℝ)/10000) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    simp only [x]; rw [e,← hU]; rw [← hU] at this
    have h4 : 4*κ/μ*Ustar (nS j)*μ=4*(Ustar (nS j)*κ) := by field_simp
    nlinarith
  -- `N=(4x/μ)^{20}`
  have hNx : N^2=(4/μ)^(40:ℕ)*x j^40 := by
    have e1 : 4/μ*x j=N^((1:ℝ)/20) := by simp only [x]; field_simp; first | rfl | skip
    have e2 : (N^((1:ℝ)/20))^(40:ℕ)=N^2 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul n0.le]; norm_num
    rw [← e2,← e1,mul_pow]
  have hx0 : 0 ≤ x j := by simp only [x]; positivity
  have hpos : 0 ≤ Ustar (nS j)*(Cl*Real.exp (Ustar (nS j)*κ)*Real.exp (-(μ*N^((1:ℝ)/20)/2))) := by positivity
  rw [abs_of_nonneg hpos,Real.rpow_neg_one]
  have hexp : Real.exp (Ustar (nS j)*κ)*Real.exp (-(μ*N^((1:ℝ)/20)/2)) ≤ Real.exp (-x j) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have : μ*N^((1:ℝ)/20)/2=2*x j := by simp only [x]; ring
    linarith
  have h5 : x j^40*Real.exp (-x j) < 1/K := h1
  calc Ustar (nS j)*(Cl*Real.exp (Ustar (nS j)*κ)*Real.exp (-(μ*N^((1:ℝ)/20)/2)))
      ≤ N*(Cl*Real.exp (-x j)) := by
        rw [mul_assoc Cl]
        exact mul_le_mul hUN (mul_le_mul_of_nonneg_left hexp hCl) (by positivity) n0.le
    _ ≤ N⁻¹ := by
        have hb : N*(Cl*Real.exp (-x j))*N ≤ 1 := by
          have e : N*(Cl*Real.exp (-x j))*N=Cl*(4/μ)^(40:ℕ)*(x j^40*Real.exp (-x j)) := by
            rw [show N*(Cl*Real.exp (-x j))*N=Cl*N^2*Real.exp (-x j) by ring,hNx]; ring
          rw [e]
          have h6 : 0 ≤ x j^40*Real.exp (-x j) := by positivity
          have h7 : Cl*(4/μ)^(40:ℕ) ≤ K := by simp only [K]; linarith
          calc Cl*(4/μ)^(40:ℕ)*(x j^40*Real.exp (-x j)) ≤ K*(x j^40*Real.exp (-x j)) :=
                mul_le_mul_of_nonneg_right h7 h6
            _ ≤ K*(1/K) := mul_le_mul_of_nonneg_left h5.le hK.le
            _ = 1 := by field_simp
        rw [inv_eq_one_div,le_div_iff₀ n0]
        linarith

end SlabHeat3D
