import SlabHeat3D.M4NewErrNegl
import SlabHeat3D.QuantKernel

/-!
# M4: the kernel majorant `g_0` of the second line

`desc_rec` asks for a continuous majorant `g_0` of `‖K(t)‖` (`kernel197`) on `[0,nr]`.
`kernel_decay_q` gives `‖K(t)‖≤F e^{c(1+B)}(1+t)^{-7/6}` for `t≤Bn`; since `7/6≥14/13`,
`g_0=F e^{c(1+B)}(1+t)^{-14/13}` is one (`kernel_g0`), the form used by `negl_cut_tail`.
It is written with `|t|` so that it is continuous on `ℝ` (`g0_cont`); on `t≥0` nothing changes
(`g0_tail_head`). Its coefficient is coarse when `B≤k+1` (`coarse_expB`).
-/

namespace SlabHeat3D
open Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

/-- **The majorant `g_0`.** -/
theorem kernel_g0 {ν A : ℝ} (p : 0<ν) (ha : 0≤A) :
    ∃ E c : ℝ,0<E ∧ 3*E<ν^4 ∧ 0 ≤ c ∧ ∀ B : ℝ,0 ≤ B →
    ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) (t : ℝ),0≤t → t≤B*n →
      ‖EulerSum.kernel197 (hartreeEnergyRoot n M p zero_le_one hε hs) t true‖ ≤
        ((readingScale ν)^2*(1/ν^2)^2*Real.exp (c*(1+B)))*(1+|t|)^(-((14:ℝ)/13)) := by
  obtain ⟨E,c,hE,hE4,hc,h⟩ := EulerSum.kernel_decay_q p ha
  refine ⟨E,c,hE,hE4,hc,fun B hB n M _ hA ε hε hεE hs t ht htB => ?_⟩
  refine (h B hB n M hA ε hε hεE hs t ht htB true).trans ?_
  have : (1+t)^(-((7:ℝ)/6)) ≤ (1+t)^(-((14:ℝ)/13)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have p0 : 0 ≤ (readingScale ν)^2*(1/ν^2)^2*Real.exp (c*(1+B)) := by positivity
  rw [abs_of_nonneg ht]
  calc _ = ((readingScale ν)^2*(1/ν^2)^2*Real.exp (c*(1+B)))*(1+t)^(-((7:ℝ)/6)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this p0

theorem g0_cont (a : ℝ) : Continuous (fun t : ℝ => a*(1+|t|)^(-((14:ℝ)/13))) :=
  continuous_const.mul ((continuous_const.add continuous_abs).rpow_const fun t =>
    Or.inl (by simp only [Pi.add_apply]; have := abs_nonneg t; linarith))

theorem g0_int_eq (a x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∫ t in x..y,a*(1+|t|)^(-((14:ℝ)/13)) = ∫ t in x..y,a*(1+t)^(-((14:ℝ)/13)) := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  have : 0 ≤ t := by rcases Set.mem_uIcc.1 ht with h|h <;> linarith [h.1]
  simp only [abs_of_nonneg this]

variable {nS : ℕ → ℕ}

/-- `e^{c(1+B)}` is coarse for `0≤B≤k+1`. -/
theorem coarse_expB (hn : Tendsto nS atTop atTop) {c : ℝ} (hc : 0 ≤ c) (BS : ℕ → ℝ)
    (hB : ∀ j,BS j ≤ (cutDegree (nS j):ℝ)+1) : Coarse nS (fun j => Real.exp (c*(1+BS j))) :=
  coarse_of_le_exp hn (C:=18*c) (by positivity) (Eventually.of_forall fun j => by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have m := mono_le (nS j) (a:=1) (b:=0) (by norm_num) (by norm_num)
    simp only [pow_one,pow_zero,mul_one] at m
    have : 1+BS j ≤ 18*(1+(cutDegree (nS j):ℝ)^11*cutU (nS j)^3) := by
      have : (0:ℝ) ≤ (cutDegree (nS j):ℝ)^11*cutU (nS j)^3 := by
        have := cutU_nonneg (nS j); positivity
      linarith [hB j]
    nlinarith)

/-- The tail and head of `g_0` at the cut `U_*`. -/
theorem g0_tail_head (hn : Tendsto nS atTop atTop) (cS NS : ℕ → ℝ) (hc : Coarse nS cS)
    (hN : ∀ j,EulerSum.Ustar (nS j) ≤ NS j) :
    Negl nS (fun j => ∫ t in EulerSum.Ustar (nS j)..NS j,cS j*(1+|t|)^(-((14:ℝ)/13))) ∧
    Coarse nS (fun j => ∫ t in (0)..EulerSum.Ustar (nS j),cS j*(1+|t|)^(-((14:ℝ)/13))) := by
  obtain ⟨h1,h2⟩ := negl_cut_tail hn cS NS hc hN
  have U0 : ∀ j,0 ≤ EulerSum.Ustar (nS j) := fun j => EulerSum.Ustar_nonneg _
  refine ⟨h1.mono (Eventually.of_forall fun j => le_of_eq ?_),h2.mono (Eventually.of_forall fun j => le_of_eq ?_)⟩
  · rw [g0_int_eq _ _ _ (U0 j) ((U0 j).trans (hN j))]
  · rw [g0_int_eq _ _ _ le_rfl (U0 j)]

end
end SlabHeat3D
