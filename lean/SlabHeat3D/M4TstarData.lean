import SlabHeat3D.M4FourierSizes
import SlabHeat3D.M4ExpSmall

/-!
# M4: the insertion data of the test have coarse size

growing.tex, eq:gr-P with `T=T_*=e^{ku_*}`: `gr_fourier_sizes` gives, for `T\ge2`, data `(a,τ,z)`
approximating `d^T` to `T^{-2}` with `\sum|a_i|\le T^{C_0}` and `|τ_i|\le T^{C_0}`. Along the
sequence, `T_*\ge2` eventually and `T_*^{C_0}=e^{C_0ku_*}` is coarse (`coarse_Tstar`), so the
coefficient sum `s_a` and the time range `H=T_*^{C_0}` that enter the reading error `ρ'` of the test
insertion (`gr_shift_leg`, `negl_rhoB`) are coarse.
-/

namespace SlabHeat3D
open Filter Topology EulerSum

variable {nS : ℕ → ℕ}

/-- `T_*=e^{ku_*}` -/
noncomputable def Tst (n : ℕ) : ℝ := Real.exp ((cutDegree n:ℝ)*cutU n)

theorem Tst_ge (hn : Tendsto nS atTop atTop) : ∀ᶠ k in atTop,2 ≤ Tst (nS k) := by
  filter_upwards [(cutDegree_seq hn).eventually_ge_atTop 1] with k hk
  unfold Tst
  have h2 : Real.log 2 ≤ (cutDegree (nS k):ℝ)*cutU (nS k) := by
    have := cutU_ge (nS k)
    have h0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  calc (2:ℝ)=Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    _ ≤ _ := Real.exp_le_exp.2 h2

theorem coarse_Tst_rpow (hn : Tendsto nS atTop atTop) {C0 : ℝ} (hC : 0 ≤ C0) :
    Coarse nS (fun k => Tst (nS k)^C0) := by
  have h := coarse_Tstar hn hC
  refine h.mono (Eventually.of_forall fun k => le_of_eq ?_)
  unfold Tst
  rw [← Real.exp_mul,mul_comm]

/-- **The test insertion data**: eventually there are data at `T=T_*` approximating `d^{T_*}`,
with symmetric index sets, whose coefficient sum and time range are at most the coarse `T_*^{C_0}`. -/
theorem tstar_data {ν : ℝ} (p : 0<ν) (hn : Tendsto nS atTop atTop) :
    ∃ C0 : ℝ,0 ≤ C0 ∧ Coarse nS (fun k => Tst (nS k)^C0) ∧ ∀ᶠ k in atTop,2 ≤ Tst (nS k) ∧
    ∃ (ι : Type) (_ : Fintype ι) (a τ : ι → ℝ) (z : ι → ℤ × ℤ),
    (∀ (s : Bool) (w : SlabWave),‖dT ν (Tst (nS k)) w s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν w)))*
      (fourier (z i).1 w.2.1*fourier (z i).2 w.2.2)‖ ≤ Tst (nS k)^(-2:ℝ)) ∧
    ∑ i,|a i| ≤ Tst (nS k)^C0 ∧ (∀ i,|τ i| ≤ Tst (nS k)^C0) ∧
    (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2)) ∧
    (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2)) := by
  obtain ⟨C0,hC0,h⟩ := gr_fourier_sizes p
  refine ⟨C0,hC0,coarse_Tst_rpow hn hC0,?_⟩
  filter_upwards [Tst_ge hn] with k hk
  exact ⟨hk,h _ hk⟩

end SlabHeat3D
