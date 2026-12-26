import Mathlib

/-!
# M4: the cutoff of the growing-degree test

technical.tex, "A growing-degree test": `χ=χ_0(r/B_*)`. Here `χ_0` is the smooth bump of Mathlib
centred at `1/4` with radii `1/8`, `1/4` (`chi0`): `0\le χ_0\le1`, `χ_0=1` on `[1/8,3/8]`,
`χ_0=0` outside `(0,1/2)`, `C^1` with a bounded derivative (`chi0_deriv_bound`), hence Lipschitz
(`chi0_lip`), and `∫_0^1χ_0\ge1/4` (`chi0_int`). For `B>0`, `χ(r)=χ_0(r/B)` (`testChi`) vanishes
at `0` and for `r\ge B/2`, and `∫_0^Bχ=B∫_0^1χ_0\ge B/4` (`testChi_int`): "Divide by
`B_*∫_0^1χ_0`".
-/

namespace SlabHeat3D
open Set MeasureTheory intervalIntegral

noncomputable section

/-- The bump of the test cutoff. -/
def chi0Bump : ContDiffBump (1/4:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩

/-- `χ_0`. -/
def chi0 (x : ℝ) : ℝ := chi0Bump x

theorem chi0_contDiff : ContDiff ℝ 1 chi0 := chi0Bump.contDiff

theorem chi0_nonneg (x : ℝ) : 0 ≤ chi0 x := chi0Bump.nonneg

theorem chi0_le_one (x : ℝ) : chi0 x ≤ 1 := chi0Bump.le_one

theorem chi0_abs_le (x : ℝ) : |chi0 x| ≤ 1 := by
  rw [abs_of_nonneg (chi0_nonneg x)]; exact chi0_le_one x

theorem chi0_eq_zero {x : ℝ} (h : x ≤ 0 ∨ 1/2 ≤ x) : chi0 x = 0 := by
  unfold chi0
  refine chi0Bump.zero_of_le_dist ?_
  change (1/4:ℝ) ≤ dist x (1/4)
  rw [Real.dist_eq]
  rcases h with h|h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

theorem chi0_zero : chi0 0 = 0 := chi0_eq_zero (Or.inl le_rfl)

theorem chi0_eq_one {x : ℝ} (h1 : 1/8 ≤ x) (h2 : x ≤ 3/8) : chi0 x = 1 := by
  unfold chi0
  refine chi0Bump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
  change -(1/8:ℝ) ≤ x-1/4 ∧ x-1/4 ≤ 1/8
  constructor <;> linarith

theorem chi0_differentiable : Differentiable ℝ chi0 := chi0_contDiff.differentiable one_ne_zero

theorem chi0_hasDerivAt (x : ℝ) : HasDerivAt chi0 (deriv chi0 x) x :=
  (chi0_differentiable x).hasDerivAt

theorem chi0_deriv_cont : Continuous (deriv chi0) := chi0_contDiff.continuous_deriv le_rfl

theorem chi0_deriv_zero {x : ℝ} (h : x < 0 ∨ 1/2 < x) : deriv chi0 x = 0 := by
  have hev : chi0 =ᶠ[nhds x] fun _ => 0 := by
    rcases h with h|h
    · filter_upwards [Iio_mem_nhds h] with y hy; exact chi0_eq_zero (Or.inl (le_of_lt hy))
    · filter_upwards [Ioi_mem_nhds h] with y hy; exact chi0_eq_zero (Or.inr (le_of_lt hy))
  rw [hev.deriv_eq]; simp

/-- **`χ_0'` is bounded.** -/
theorem chi0_deriv_bound : ∃ D : ℝ,0 ≤ D ∧ ∀ x,|deriv chi0 x| ≤ D := by
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1/2)).exists_bound_of_continuousOn
    chi0_deriv_cont.continuousOn
  refine ⟨max D 0,le_max_right _ _,fun x => ?_⟩
  by_cases hx : x ∈ Icc (0:ℝ) (1/2)
  · exact (by simpa [Real.norm_eq_abs] using hD x hx : |deriv chi0 x| ≤ D).trans (le_max_left _ _)
  · have : x < 0 ∨ 1/2 < x := by
      simp only [mem_Icc,not_and_or,not_le] at hx; exact hx
    rw [chi0_deriv_zero this,abs_zero]; exact le_max_right _ _

/-- **`χ_0` is Lipschitz.** -/
theorem chi0_lip {D : ℝ} (hD : ∀ x,|deriv chi0 x| ≤ D) (x y : ℝ) :
    |chi0 x-chi0 y| ≤ D*|x-y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f:=chi0) (s:=univ) (C:=D)
    (fun z _ => chi0_differentiable z) (fun z _ => by simpa [Real.norm_eq_abs] using hD z) convex_univ
    (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using h

theorem chi0_cont : Continuous chi0 := chi0_differentiable.continuous

/-- **`∫_0^1χ_0\ge1/4`.** -/
theorem chi0_int : (1/4:ℝ) ≤ ∫ x in (0:ℝ)..1,chi0 x := by
  have hi : ∀ a b : ℝ,IntervalIntegrable chi0 volume a b := fun a b => chi0_cont.intervalIntegrable a b
  have h1 : ∫ x in (0:ℝ)..1,chi0 x = (∫ x in (0:ℝ)..(1/8),chi0 x)+(∫ x in (1/8:ℝ)..(3/8),chi0 x)+
      ∫ x in (3/8:ℝ)..1,chi0 x := by
    rw [integral_add_adjacent_intervals (hi _ _) (hi _ _),integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have h2 : ∫ x in (1/8:ℝ)..(3/8),chi0 x = 1/4 := by
    rw [integral_congr (g:=fun _ => (1:ℝ)) (fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx; exact chi0_eq_one hx.1 hx.2)]
    simp; norm_num
  have h3 : 0 ≤ ∫ x in (0:ℝ)..(1/8),chi0 x := integral_nonneg (by norm_num) fun x _ => chi0_nonneg x
  have h4 : 0 ≤ ∫ x in (3/8:ℝ)..1,chi0 x := integral_nonneg (by norm_num) fun x _ => chi0_nonneg x
  linarith

/-- The cutoff `χ(r)=χ_0(r/B)`. -/
def testChi (B : ℝ) (r : ℝ) : ℝ := chi0 (r/B)

/-- Its derivative. -/
def testChi' (B : ℝ) (r : ℝ) : ℝ := deriv chi0 (r/B)*B⁻¹

theorem testChi_hasDerivAt (B r : ℝ) : HasDerivAt (testChi B) (testChi' B r) r := by
  have h := (chi0_hasDerivAt (r/B)).comp r ((hasDerivAt_id r).div_const B)
  simpa [testChi,testChi',Function.comp_def,div_eq_mul_inv] using h

theorem testChi'_cont (B : ℝ) : Continuous (testChi' B) :=
  (chi0_deriv_cont.comp (continuous_id.div_const B)).mul continuous_const

theorem testChi_cont (B : ℝ) : Continuous (testChi B) := chi0_cont.comp (continuous_id.div_const B)

theorem testChi_zero (B : ℝ) : testChi B 0 = 0 := by simp [testChi,chi0_zero]

theorem testChi_abs_le (B r : ℝ) : |testChi B r| ≤ 1 := chi0_abs_le _

theorem testChi_sq_le (B r : ℝ) : testChi B r^2 ≤ 1 := by
  have h := testChi_abs_le B r
  have : testChi B r^2 = |testChi B r|^2 := (sq_abs _).symm
  rw [this]; nlinarith [abs_nonneg (testChi B r)]

theorem testChi_late {B r : ℝ} (hB : 0<B) (hr : B/2 ≤ r) : testChi B r = 0 := by
  unfold testChi; refine chi0_eq_zero (Or.inr ?_)
  rw [le_div_iff₀ hB]; linarith

theorem testChi'_abs_le {B D : ℝ} (hB : 0<B) (hD : ∀ x,|deriv chi0 x| ≤ D) (r : ℝ) :
    |testChi' B r| ≤ D/B := by
  unfold testChi'
  rw [abs_mul,abs_inv,abs_of_pos hB,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hD _) (inv_nonneg.2 hB.le)

theorem testChi_lip {B D : ℝ} (hB : 0<B) (hD : ∀ x,|deriv chi0 x| ≤ D) {r u : ℝ} (hu : u ≤ r) :
    |testChi B u-testChi B r| ≤ D/B*(r-u) := by
  unfold testChi
  refine (chi0_lip hD _ _).trans (le_of_eq ?_)
  rw [← sub_div,abs_div,abs_of_pos hB,abs_of_nonpos (by linarith)]
  ring

/-- **`∫_0^Bχ=B∫_0^1χ_0\ge B/4`.** -/
theorem testChi_int {B : ℝ} (hB : 0<B) : B/4 ≤ ∫ r in (0:ℝ)..B,testChi B r := by
  have e : ∫ r in (0:ℝ)..B,testChi B r = B*∫ x in (0:ℝ)..1,chi0 x := by
    have := intervalIntegral.integral_comp_div (a:=0) (b:=B) chi0 hB.ne'
    simp only [testChi]
    rw [this]; simp [div_self hB.ne']
  rw [e]
  have := chi0_int
  nlinarith

end
end SlabHeat3D
