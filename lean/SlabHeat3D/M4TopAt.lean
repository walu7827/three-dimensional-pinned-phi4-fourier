import SlabHeat3D.M4ResSplit
import SlabHeat3D.M4TopRead
import SlabHeat3D.M4LamNorm
import SlabHeat3D.M4ZPol

/-!
# M4: the last rise of the trial, integrated

Read-back item 5 (technical.tex, "the last uncancelled rise costs `Ck\exp(C(k+1)^5-k^8/2)`") for
one slab. `toprise_at`: if le:gr-weak gives `d(h_{m'+2})\le(‖x‖+‖Π_W𝒦^*x‖)Λ` and
`\int_0^B\|Z_{m'}\|\le I_0`, then `\int_0^B|\mathrm{rise}_{m'}|` is at most
`|nε|\big((j+2)!(j+1)(m+2)e^{c(m+1)}Λ+\sqrt2\sqrt{(j+2)!}e^{c(m'+3)}ερc_𝖱\big)I_0` times
`‖x‖_-+‖Π_W𝒦^*x‖_-`. The plain norms go to the weighted ones by `norm_le_lamI`, the test grade
by `grV_le_lamI`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor MeasureTheory
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "H" => MeasureTheory.Lp ℝ 2 (gibbs n M 1 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) one_pos zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "KG" => kgV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "PW" => projW (n:=n) (M:=M) one_pos zero_le_one hε
local notation "LAMI" => lamInvV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "O" => slotObservable one_pos zero_le_one hε

set_option maxHeartbeats 8000000 in
/-- **The last rise of the trial, integrated over the slab.** -/
theorem toprise_at (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (m mm : ℕ) (hmm : mm+4 ≤ m+1)
    {c : ℝ} (hc : 0 ≤ c) {B : ℝ} (hB : 0 ≤ B)
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    {ρ : ℝ} {O' : symmetricTensors J (2*(mm+2)+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {Q'}
    (hD : DiagonalGradeEstimate (U) 1 1 ε ρ O' (Eg (mm+2)) Q') (hερ0 : 0 ≤ ε*ρ) (hερ : ε*ρ ≤ 1/2)
    (x : PS (2*(m+1))) (h : ∀ k,SlotArray J (2*k+2)) (hh : ∀ k,SlotSymmetric (h k))
    (exc : ∀ k (hk : k ≤ m),(O (U) (h k)).val=((GR m ⟨k+1,by omega⟩ x : PS (2*(m+1))) : H))
    {Λ I0 : ℝ} (hΛ : 0 ≤ Λ)
    (hdR : dRead (U) (WithLp.toLp 2 (h (mm+2)) : Ten J (2*(mm+2)+2)) ≤
      (‖x‖+‖PW m (ContinuousLinearMap.adjoint (KG (m+1)) x)‖)*Λ)
    (hI : ∫ u in (0)..B,‖zTTr hε hs b0 Hh sc a τ z χ C P mm u‖ ≤ I0) :
    ∫ r in (0)..B,|riseRd (ε:=ε) Eg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h mm| ≤
      |(n:ℝ)*ε| *((((2*(mm+2)+2).factorial:ℝ)*(((2*mm+3:ℕ):ℝ)+1)*((((m+2:ℕ):ℝ)*Real.exp (c*((m+1:ℕ):ℝ)))*Λ)+
        Real.sqrt 2*Real.sqrt ((2*(mm+2)+2).factorial:ℝ)*Real.exp (c*((mm+3:ℕ):ℝ))*(ε*ρ)*raiseCost 1 (2*mm+3))*I0)*
      (‖LAMI m c x‖+‖LAMI m c (PW m (ContinuousLinearMap.adjoint (KG (m+1)) x))‖) := by
  have h1 := norm_le_lamI one_pos zero_le_one hε m hc x
  have h2 := norm_le_lamI one_pos zero_le_one hε m hc (PW m (ContinuousLinearMap.adjoint (KG (m+1)) x))
  have hS0 : 0 ≤ ‖LAMI m c x‖+‖LAMI m c (PW m (ContinuousLinearMap.adjoint (KG (m+1)) x))‖ := by positivity
  generalize hyd : PW m (ContinuousLinearMap.adjoint (KG (m+1)) x)=y at h2 hS0 hdR ⊢
  obtain ⟨S,hSd⟩ : ∃ S,S=‖LAMI m c x‖+‖LAMI m c y‖ := ⟨_,rfl⟩
  rw [← hSd] at hS0 ⊢
  obtain ⟨em,hemd⟩ : ∃ em,em=((m+2:ℕ):ℝ)*Real.exp (c*((m+1:ℕ):ℝ)) := ⟨_,rfl⟩
  rw [← hemd] at h1 h2
  have hem : 0 ≤ em := by rw [hemd]; positivity
  -- the plain norms
  have hxy : ‖x‖+‖y‖ ≤ em*S := by
    rw [hSd,mul_add em]; exact add_le_add h1 h2
  -- the test grade
  have hN : ‖(O (U) (h (mm+2))).val‖ ≤ Real.exp (c*((mm+3:ℕ):ℝ))*S := by
    rw [exc (mm+2) (by omega)]
    refine (grV_le_lamI one_pos zero_le_one hε m c ⟨mm+2+1,by omega⟩ x).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [hSd]; linarith [norm_nonneg (LAMI m c y)]
  have hdR' : dRead (U) (WithLp.toLp 2 (h (mm+2)) : Ten J (2*(mm+2)+2)) ≤ (em*Λ)*S := by
    refine hdR.trans ?_
    calc (‖x‖+‖y‖)*Λ ≤ (em*S)*Λ := mul_le_mul_of_nonneg_right hxy hΛ
      _ = _ := by ring
  -- the pointwise bound
  set K0 := |(n:ℝ)*ε| *((((2*(mm+2)+2).factorial:ℝ)*(((2*mm+3:ℕ):ℝ)+1)*(em*Λ)+
        Real.sqrt 2*Real.sqrt ((2*(mm+2)+2).factorial:ℝ)*Real.exp (c*((mm+3:ℕ):ℝ))*(ε*ρ)*raiseCost 1 (2*mm+3))) with hK0
  have hK00 : 0 ≤ K0 := by
    rw [hK0]
    refine mul_nonneg (abs_nonneg _) (add_nonneg (by positivity) ?_)
    exact mul_nonneg (mul_nonneg (by positivity) hερ0) (Real.sqrt_nonneg _)
  have hpt : ∀ r,|riseRd (ε:=ε) Eg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h mm| ≤
      K0*S*‖zTTr hε hs b0 Hh sc a τ z χ C P mm r‖ := by
    intro r
    have := top_read_le one_pos hε hs Eg (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h mm (hh _) hD hερ0 hερ
      hdR' hN
    refine this.trans (le_of_eq ?_)
    simp only [WithLp.toLp_ofLp,hK0]
    ring
  have hRc : Continuous fun r => K0*S*‖zTTr hε hs b0 Hh sc a τ z χ C P mm r‖ :=
    continuous_const.mul (zTTr_cont hε hs b0 Hh sc a τ z hχ C P mm).norm
  have hfin : (∫ r in (0)..B,K0*S*‖zTTr hε hs b0 Hh sc a τ z χ C P mm r‖) ≤ K0*I0*S := by
    rw [intervalIntegral.integral_const_mul]
    calc K0*S*(∫ r in (0)..B,‖zTTr hε hs b0 Hh sc a τ z χ C P mm r‖) ≤ K0*S*I0 :=
          mul_le_mul_of_nonneg_left hI (mul_nonneg hK00 hS0)
      _ = _ := by ring
  have hI00 : 0 ≤ I0 := le_trans (intervalIntegral.integral_nonneg hB fun u _ => norm_nonneg _) hI
  by_cases hint : IntervalIntegrable (fun r => |riseRd (ε:=ε) Eg (U)⁻¹
      (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h mm|) volume 0 B
  · refine (intervalIntegral.integral_mono_on hB hint (hRc.intervalIntegrable _ _) fun r _ => hpt r).trans ?_
    refine hfin.trans (le_of_eq ?_)
    rw [hK0,hemd,hSd]; ring
  · rw [intervalIntegral.integral_undef hint]
    have : 0 ≤ K0*I0*S := by positivity
    calc (0:ℝ) ≤ K0*I0*S := this
      _ = _ := by rw [hK0,hemd,hSd]; ring

end
end SlabHeat3D
