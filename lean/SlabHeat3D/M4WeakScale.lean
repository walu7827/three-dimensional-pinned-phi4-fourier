import SlabHeat3D.M4WeakTest

/-!
# M4: the test of (weak) may be built for normalized `F`

The conditions on the test `Z_pol` in `weakAt_of_test` are homogeneous of degree one in `F`: `Z_pol`
and the source `χD_F` are linear in `F`, and every bound carries one factor `‖F‖`. So it suffices to
build the test for `‖F‖=t` with a fixed `t>0` (`weakAt_of_test_norm`): for `F\ne0` the test of
`(t/‖F‖)F` divided by `t/‖F‖` is a test of `F`, and `F=0` has the test `Z_pol=0` with a constant `χ`.
This is how the source `nεχ\mathsf R_2O_2^{-1}F` is normalized before the coarse bounds are used.
-/

namespace SlabHeat3D
open MeasureTheory Function SlabHeat3D.FiniteMin Set intervalIntegral
open scoped InnerProductSpace

variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε
local notation "PI2" => pi2V (n:=n) (M:=M) hν hg hε hs
local notation "KEV" => keV (n:=n) (M:=M) hν hg hε hs
local notation "LAM" => lamV (n:=n) (M:=M) hν hg hε
local notation "LAMI" => lamInvV (n:=n) (M:=M) hν hg hε
local notation "PW" => projW (n:=n) (M:=M) hν hg hε
local notation "KG" => kgV (n:=n) (M:=M) hν hg hε

/-- The test of `weakAt_of_test` for one `F`. -/
def WeakTestFor (m : ℕ) (c B ι a s e : ℝ) (F : PS (2*(m+1))) : Prop :=
  ∃ (χ : ℝ → ℝ) (Z Z' : ℝ → PS (2*(m+1))),Continuous χ ∧ Continuous Z' ∧ (∀ r,HasDerivAt Z (Z' r) r) ∧
    Z 0=0 ∧ (∀ r ∈ Icc 0 B,PW m (Z r)=Z r) ∧ ι ≤ |∫ r in (0)..B,χ r| ∧
    ‖LAM m c (Z B)‖ ≤ a*‖F‖ ∧ (∀ r ∈ Icc 0 B,‖LAM m c (Z r)‖ ≤ s*‖F‖) ∧
    ∀ x : PS (2*(m+1)),∫ r in (0)..B,|⟪x,Z' r+χ r • (KG (m+1) F-KEV (m+1) (Nat.le_add_left 1 m)
      (effectiveMatrix hν hg hε hs) F)+KG (m+1) (Z r)⟫_ℝ| ≤ e*‖F‖*‖LAMI m c x‖

theorem weakTest_zero (m : ℕ) (c : ℝ) {B ι a s e : ℝ} (hB : 0<B) (ha : 0 ≤ a) (hs0 : 0 ≤ s) (he : 0 ≤ e) :
    WeakTestFor (n:=n) (M:=M) hν hg hε hs m c B ι a s e 0 := by
  refine ⟨fun _ => ι/B,fun _ => 0,fun _ => 0,continuous_const,continuous_const,fun r => hasDerivAt_const _ _,
    rfl,fun r _ => map_zero _,?_,?_,fun r _ => ?_,fun x => ?_⟩
  · rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_div_cancel₀ _ hB.ne']; exact le_abs_self _
  · simp
  · simp
  · simp

theorem weakTest_smul (m : ℕ) (c : ℝ) {B ι a s e : ℝ} {F : PS (2*(m+1))} {lm : ℝ} (hlm : 0<lm)
    (h : WeakTestFor (n:=n) (M:=M) hν hg hε hs m c B ι a s e (lm • F)) : WeakTestFor (n:=n) (M:=M) hν hg hε hs m c B ι a s e F := by
  obtain ⟨χ,Z,Z',hχ,hZ',hd,hZ0,hPZ,hι,hZB,hZs,hE⟩ := h
  have hl : 0 < lm⁻¹ := inv_pos.2 hlm
  have hn : ‖lm • F‖=lm*‖F‖ := by rw [norm_smul,Real.norm_of_nonneg hlm.le]
  refine ⟨χ,fun r => lm⁻¹ • Z r,fun r => lm⁻¹ • Z' r,hχ,(lm⁻¹ • ContinuousLinearMap.id ℝ (PS (2*(m+1)))).continuous.comp hZ',
    fun r => by simpa using ((lm⁻¹ • ContinuousLinearMap.id ℝ (PS (2*(m+1)))).hasFDerivAt).comp_hasDerivAt r (hd r),
    by simp [hZ0],fun r hr => by rw [map_smul,hPZ r hr],hι,?_,fun r hr => ?_,fun x => ?_⟩
  · rw [map_smul,norm_smul,Real.norm_of_nonneg hl.le]
    calc lm⁻¹*‖LAM m c (Z B)‖ ≤ lm⁻¹*(a*‖lm • F‖) := mul_le_mul_of_nonneg_left hZB hl.le
      _ = a*‖F‖ := by rw [hn]; field_simp
  · rw [map_smul,norm_smul,Real.norm_of_nonneg hl.le]
    calc lm⁻¹*‖LAM m c (Z r)‖ ≤ lm⁻¹*(s*‖lm • F‖) := mul_le_mul_of_nonneg_left (hZs r hr) hl.le
      _ = s*‖F‖ := by rw [hn]; field_simp
  · have e1 : ∀ r,⟪x,lm⁻¹ • Z' r+χ r • (KG (m+1) F-KEV (m+1) (Nat.le_add_left 1 m)
        (effectiveMatrix hν hg hε hs) F)+KG (m+1) (lm⁻¹ • Z r)⟫_ℝ=
        lm⁻¹*⟪x,Z' r+χ r • (KG (m+1) (lm • F)-KEV (m+1) (Nat.le_add_left 1 m)
        (effectiveMatrix hν hg hε hs) (lm • F))+KG (m+1) (Z r)⟫_ℝ := fun r => by
      rw [← inner_smul_right]
      congr 1
      simp only [map_smul,smul_add,smul_sub,smul_smul]
      have h1 : lm⁻¹*(χ r*lm)=χ r := by field_simp
      simp only [h1]
    simp_rw [e1,abs_mul,abs_of_pos hl]
    rw [intervalIntegral.integral_const_mul]
    calc lm⁻¹*∫ r in (0)..B,|⟪x,Z' r+χ r • (KG (m+1) (lm • F)-KEV (m+1) (Nat.le_add_left 1 m)
          (effectiveMatrix hν hg hε hs) (lm • F))+KG (m+1) (Z r)⟫_ℝ| ≤
          lm⁻¹*(e*‖lm • F‖*‖LAMI m c x‖) := mul_le_mul_of_nonneg_left (hE x) hl.le
      _ = e*‖F‖*‖LAMI m c x‖ := by rw [hn]; field_simp

/-- **(weak) from tests for normalized `F`.** -/
theorem weakAt_of_test_norm (m : ℕ) (c : ℝ) {B ι a s e t : ℝ} (hB : 0 ≤ B) (hι : 0<ι) (hBs : 0<B*s)
    (ha : 0 ≤ a) (hs0 : 0 ≤ s) (he : 0 ≤ e) (ht : 0<t)
    (htest : ∀ F : PS (2*(m+1)),PI2 (m+1) (Nat.le_add_left 1 m) F=F → ‖F‖=t →
      WeakTestFor (n:=n) (M:=M) hν hg hε hs m c B ι a s e F) :
    WeakAt (n:=n) (M:=M) hν hg hε hs m c ((a+e)/(B*s)) (B*s/ι) := by
  have hB0 : 0<B := by
    rcases eq_or_lt_of_le hB with h|h
    · rw [← h,zero_mul] at hBs; exact absurd hBs (lt_irrefl 0)
    · exact h
  refine weakAt_of_test hν hg hε hs m c hB hι hBs fun F hF => ?_
  change WeakTestFor (n:=n) (M:=M) hν hg hε hs m c B ι a s e F
  rcases eq_or_ne F 0 with h0|h0
  · rw [h0]; exact weakTest_zero hν hg hε hs m c hB0 ha hs0 he
  · have hF0 : 0<‖F‖ := norm_pos_iff.2 h0
    have hlm : 0 < t/‖F‖ := div_pos ht hF0
    refine weakTest_smul hν hg hε hs m c hlm (htest _ (by rw [map_smul,hF]) ?_)
    rw [norm_smul,Real.norm_of_nonneg hlm.le,div_mul_cancel₀ _ hF0.ne']

end SlabHeat3D
