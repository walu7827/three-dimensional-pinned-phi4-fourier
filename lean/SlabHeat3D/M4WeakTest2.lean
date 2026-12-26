import SlabHeat3D.M4WeakScale

/-!
# M4: the read-back test with the paper's normalization of `x`

growing.tex, §"The three-leg weak test": "Fix `x` … with `‖x‖+‖Π_W\K^*x‖\le1`". The errors of the
microscopic equation in Appendices growing/directional are bounded for such `x`, so by homogeneity
they cost `e‖F‖(‖x‖_-+‖Π_W\K^*x‖_-)`, not `e‖F‖‖x‖_-` alone. `WeakTestFor2` records this test and
`weakAt_of_test_norm2` gives (weak) with `δ=(a+e)/(Bs+e)` and `C_0=(Bs+e)/ι`.
-/

namespace SlabHeat3D
open MeasureTheory Function SlabHeat3D.FiniteMin Set intervalIntegral
open scoped InnerProductSpace
noncomputable section

variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε
local notation "PI2" => pi2V (n:=n) (M:=M) hν hg hε hs
local notation "KEV" => keV (n:=n) (M:=M) hν hg hε hs
local notation "LAM" => lamV (n:=n) (M:=M) hν hg hε
local notation "LAMI" => lamInvV (n:=n) (M:=M) hν hg hε
local notation "PW" => projW (n:=n) (M:=M) hν hg hε
local notation "KG" => kgV (n:=n) (M:=M) hν hg hε

set_option backward.isDefEq.respectTransparency false in
/-- The test of (weak) for one `F`, errors charged to `‖x‖_-+‖Π_W\K^*x‖_-`. -/
def WeakTestFor2 (m : ℕ) (c B ι a s e : ℝ) (F : PS (2*(m+1))) : Prop :=
  ∃ (χ : ℝ → ℝ) (Z Z' : ℝ → PS (2*(m+1))),Continuous χ ∧ Continuous Z' ∧ (∀ r,HasDerivAt Z (Z' r) r) ∧
    Z 0=0 ∧ (∀ r ∈ Icc 0 B,PW m (Z r)=Z r) ∧ ι ≤ |∫ r in (0)..B,χ r| ∧
    ‖LAM m c (Z B)‖ ≤ a*‖F‖ ∧ (∀ r ∈ Icc 0 B,‖LAM m c (Z r)‖ ≤ s*‖F‖) ∧
    ∀ x : PS (2*(m+1)),∫ r in (0)..B,|⟪x,Z' r+χ r • (KG (m+1) F-KEV (m+1) (Nat.le_add_left 1 m)
      (effectiveMatrix hν hg hε hs) F)+KG (m+1) (Z r)⟫_ℝ| ≤
        e*‖F‖*(‖LAMI m c x‖+‖LAMI m c (PW m (ContinuousLinearMap.adjoint (KG (m+1)) x))‖)

theorem weak_alg2 {ι B s a e d I u v f : ℝ} (hι : 0<ι) (hBs : 0<B*s) (he : 0 ≤ e) (hf : 0 ≤ f) (hd : 0 ≤ d)
    (hI : ι ≤ I) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : d*I ≤ u*(a*f)+B*(v*(s*f))+e*f*(u+v)) :
    d ≤ (B*s+e)/ι*f*((a+e)/(B*s+e)*u+v) := by
  have h1 := mul_le_mul_of_nonneg_left hI hd
  have key : d*ι ≤ f*((a+e)*u+(B*s+e)*v) := by nlinarith
  have hp : 0 < B*s+e := by linarith
  have e : (B*s+e)/ι*f*((a+e)/(B*s+e)*u+v)=f*((a+e)*u+(B*s+e)*v)/ι := by
    generalize B*s+e=p at hp ⊢
    field_simp
  rw [e,le_div_iff₀ hι]; exact key

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- **(weak) on one slab from a read-back test with the paper's normalization.** -/
theorem weakAt_of_test2 (m : ℕ) (c : ℝ) {B ι a s e : ℝ} (hB : 0 ≤ B) (hι : 0<ι) (hBs : 0<B*s) (he : 0 ≤ e)
    (htest : ∀ F : PS (2*(m+1)),PI2 (m+1) (Nat.le_add_left 1 m) F=F →
      WeakTestFor2 (n:=n) (M:=M) hν hg hε hs m c B ι a s e F) :
    WeakAt (n:=n) (M:=M) hν hg hε hs m c ((a+e)/(B*s+e)) ((B*s+e)/ι) := by
  have hgr := grV_idem (n:=n) (M:=M) hν hg hε m
  have hga := grV_adj (n:=n) (M:=M) hν hg hε m
  have hgo := grV_orth (n:=n) (M:=M) hν hg hε m
  have hgs := grV_sum (n:=n) (M:=M) hν hg hε m
  have hw : ∀ i : Fin (m+2),Real.exp (c*i) ≠ 0 := fun i => (Real.exp_pos _).ne'
  haveI := polySpace_complete (n:=n) (M:=M) hν hg hε (2*(m+1))
  intro F hF x
  obtain ⟨χ,Z,Z',hχ,hZ',hd,hZ0,hPZ,hι',hZB,hZs,hE⟩ := htest F hF
  have h := read_back (KG (m+1)) (PW m) (LAM m c) (LAMI m c)
    (KG (m+1) F-KEV (m+1) (Nat.le_add_left 1 m) (effectiveMatrix hν hg hε hs) F) x χ Z Z'
    (gradeProj_adjoint hga _) (gradeWeight_adjoint hga _) (gradeWeight_inv hgr hgo hgs _ hw)
    hB hχ hZ' hd hZ0 hPZ hZB hZs (hE x)
  exact weak_alg2 hι hBs he (norm_nonneg F) (abs_nonneg _) hι' (norm_nonneg _) (norm_nonneg _) h

set_option backward.isDefEq.respectTransparency false in
theorem weakTest2_zero (m : ℕ) (c : ℝ) {B ι a s e : ℝ} (hB : 0<B) (ha : 0 ≤ a) (hs0 : 0 ≤ s) (he : 0 ≤ e) :
    WeakTestFor2 (n:=n) (M:=M) hν hg hε hs m c B ι a s e 0 := by
  haveI := polySpace_complete (n:=n) (M:=M) hν hg hε (2*(m+1))
  refine ⟨fun _ => ι/B,fun _ => 0,fun _ => 0,continuous_const,continuous_const,fun r => hasDerivAt_const _ _,
    rfl,fun r _ => map_zero _,?_,?_,fun r _ => ?_,fun x => ?_⟩
  · rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_div_cancel₀ _ hB.ne']; exact le_abs_self _
  · simp
  · simp
  · simp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem weakTest2_smul (m : ℕ) (c : ℝ) {B ι a s e : ℝ} {F : PS (2*(m+1))} {lm : ℝ} (hlm : 0<lm)
    (h : WeakTestFor2 (n:=n) (M:=M) hν hg hε hs m c B ι a s e (lm • F)) :
    WeakTestFor2 (n:=n) (M:=M) hν hg hε hs m c B ι a s e F := by
  haveI := polySpace_complete (n:=n) (M:=M) hν hg hε (2*(m+1))
  obtain ⟨χ,Z,Z',hχ,hZ',hd,hZ0,hPZ,hι,hZB,hZs,hE⟩ := h
  have hl : 0 < lm⁻¹ := inv_pos.2 hlm
  have hn : ‖lm • F‖=lm*‖F‖ := by rw [norm_smul,Real.norm_of_nonneg hlm.le]
  refine ⟨χ,fun r => lm⁻¹ • Z r,fun r => lm⁻¹ • Z' r,hχ,(lm⁻¹ • ContinuousLinearMap.id ℝ (PS (2*(m+1)))).continuous.comp hZ',
    fun r => by simpa using ((lm⁻¹ • ContinuousLinearMap.id ℝ (PS (2*(m+1)))).hasFDerivAt).comp_hasDerivAt r (hd r),
    by simp [hZ0],fun r hr => by simp [hPZ r hr],hι,?_,fun r hr => ?_,fun x => ?_⟩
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
          lm⁻¹*(e*‖lm • F‖*(‖LAMI m c x‖+‖LAMI m c (PW m (ContinuousLinearMap.adjoint (KG (m+1)) x))‖)) :=
            mul_le_mul_of_nonneg_left (hE x) hl.le
      _ = e*‖F‖*(‖LAMI m c x‖+‖LAMI m c (PW m (ContinuousLinearMap.adjoint (KG (m+1)) x))‖) := by
          rw [hn]; field_simp

set_option backward.isDefEq.respectTransparency false in
/-- **(weak) from tests for normalized `F`, paper normalization of `x`.** -/
theorem weakAt_of_test_norm2 (m : ℕ) (c : ℝ) {B ι a s e t : ℝ} (hB : 0 ≤ B) (hι : 0<ι) (hBs : 0<B*s)
    (ha : 0 ≤ a) (hs0 : 0 ≤ s) (he : 0 ≤ e) (ht : 0<t)
    (htest : ∀ F : PS (2*(m+1)),PI2 (m+1) (Nat.le_add_left 1 m) F=F → ‖F‖=t →
      WeakTestFor2 (n:=n) (M:=M) hν hg hε hs m c B ι a s e F) :
    WeakAt (n:=n) (M:=M) hν hg hε hs m c ((a+e)/(B*s+e)) ((B*s+e)/ι) := by
  have hB0 : 0<B := by
    rcases eq_or_lt_of_le hB with h|h
    · rw [← h,zero_mul] at hBs; exact absurd hBs (lt_irrefl 0)
    · exact h
  refine weakAt_of_test2 hν hg hε hs m c hB hι hBs he fun F hF => ?_
  rcases eq_or_ne F 0 with h0|h0
  · rw [h0]; exact weakTest2_zero hν hg hε hs m c hB0 ha hs0 he
  · have hF0 : 0<‖F‖ := norm_pos_iff.2 h0
    have hlm : 0 < t/‖F‖ := div_pos ht hF0
    refine weakTest2_smul hν hg hε hs m c hlm (htest _ (by rw [map_smul,hF]) ?_)
    rw [norm_smul,Real.norm_of_nonneg hlm.le,div_mul_cancel₀ _ hF0.ne']

set_option backward.isDefEq.respectTransparency false in
/-- **(weak) from tests for some positive multiple of each `F`.** The source of the test is
normalized through its own coefficient (`‖G‖=1` in `energy_seq`), not through `‖F‖`. -/
theorem weakAt_of_test_mul (m : ℕ) (c : ℝ) {B ι a s e : ℝ} (hB : 0 ≤ B) (hι : 0<ι) (hBs : 0<B*s)
    (ha : 0 ≤ a) (hs0 : 0 ≤ s) (he : 0 ≤ e)
    (htest : ∀ F : PS (2*(m+1)),PI2 (m+1) (Nat.le_add_left 1 m) F=F → F ≠ 0 →
      ∃ lm : ℝ,0<lm ∧ WeakTestFor2 (n:=n) (M:=M) hν hg hε hs m c B ι a s e (lm • F)) :
    WeakAt (n:=n) (M:=M) hν hg hε hs m c ((a+e)/(B*s+e)) ((B*s+e)/ι) := by
  have hB0 : 0<B := by
    rcases eq_or_lt_of_le hB with h|h
    · rw [← h,zero_mul] at hBs; exact absurd hBs (lt_irrefl 0)
    · exact h
  refine weakAt_of_test2 hν hg hε hs m c hB hι hBs he fun F hF => ?_
  rcases eq_or_ne F 0 with h0|h0
  · rw [h0]; exact weakTest2_zero hν hg hε hs m c hB0 ha hs0 he
  · obtain ⟨lm,hlm,h⟩ := htest F hF h0
    exact weakTest2_smul hν hg hε hs m c hlm h

end
end SlabHeat3D
