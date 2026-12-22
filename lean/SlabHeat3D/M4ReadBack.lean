import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# M4: reading the test back onto the microscopic equation

Paper, technical.tex, end of the proof of (weak):

> To return to the microscopic equation write `Z_pol=∑_i O_{j_i}Z_i∈W`,
> `y=Π_W𝒦^*x`. Then
> `∫_0^{B_*}⟨x,(∂_r+𝒦)Z_pol⟩dr=⟨x,Z_pol(B_*)⟩+∫_0^{B_*}⟨y,Z_pol⟩dr`.
> On the left the first source and the full quadratic descent give
> `-⟨x,D_F⟩∫χ`, […] All other terms are the errors bounded above. On the
> right the endpoint is exponentially small in `k` in the positive weighted
> norm, and the integral is bounded by `CB_*‖y‖_-‖F‖`.

We state it on an abstract finite-dimensional space, with the notation of
`FiniteMinimization`: `‖·‖_+=‖Λ·‖`, `‖·‖_-=‖Λ^{-1}·‖`, `W=ran P`. The
equation for `Z_pol` is written as `Z'+χD+KZ=E`, where `E` collects every
term other than the source; the hypothesis `hE` is the bound on the errors.
-/

namespace SlabHeat3D.FiniteMin
open ContinuousLinearMap intervalIntegral Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- `⟨u,v⟩=⟨Λ^{-1}u,Λv⟩`, hence `|⟨u,v⟩|≤‖u‖_-‖v‖_+`. -/
theorem inner_le_weighted {Λ Λi : V →L[ℝ] V} (hΛia : adjoint Λi=Λi) (hΛi : Λi.comp Λ=1) (u v : V) :
    |⟪u, v⟫| ≤ ‖Λi u‖*‖Λ v‖ := by
  have e : ⟪u, v⟫=⟪Λi u, Λ v⟫ := by
    rw [← hΛia,adjoint_inner_left]
    have := congrArg (fun T => T v) hΛi
    simp only [comp_apply,one_apply] at this
    rw [this]
  rw [e]; exact abs_real_inner_le_norm _ _

/-- **The reading-back identity and the resulting bound.** If `Z(0)=0`,
`Z(r)∈W` and `Z'+χD+KZ=E` on `[0,B]`, then
`|⟨x,D⟩||∫χ|≤‖x‖_-‖Z(B)‖_++B sup‖Z‖_+‖Π_WK^*x‖_-+∫|⟨x,E⟩|`. -/
theorem read_back (K P Λ Λi : V →L[ℝ] V) (D x : V) (χ : ℝ → ℝ) (Z Z' : ℝ → V) {B a s e : ℝ}
    (hPa : adjoint P=P) (hΛia : adjoint Λi=Λi) (hΛi : Λi.comp Λ=1)
    (hB : 0 ≤ B) (hχ : Continuous χ) (hZ' : Continuous Z') (hd : ∀ r,HasDerivAt Z (Z' r) r)
    (hZ0 : Z 0=0) (hPZ : ∀ r ∈ Icc 0 B,P (Z r)=Z r)
    (hZB : ‖Λ (Z B)‖ ≤ a) (hZs : ∀ r ∈ Icc 0 B,‖Λ (Z r)‖ ≤ s)
    (hE : ∫ r in (0)..B,|⟪x, Z' r+χ r • D+K (Z r)⟫| ≤ e) :
    |⟪x, D⟫| * |∫ r in (0)..B,χ r| ≤ ‖Λi x‖*a+B*(‖Λi (P (adjoint K x))‖*s)+e := by
  have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt
  have cE : Continuous fun r => ⟪x, Z' r+χ r • D+K (Z r)⟫ :=
    continuous_const.inner ((hZ'.add (hχ.smul continuous_const)).add (K.continuous.comp hZc))
  have cZ' : Continuous fun r => ⟪x, Z' r⟫ := continuous_const.inner hZ'
  have cK : Continuous fun r => ⟪x, K (Z r)⟫ := continuous_const.inner (K.continuous.comp hZc)
  -- `∫⟨x,Z'⟩=⟨x,Z(B)⟩`
  have ftc : ∫ r in (0)..B,⟪x, Z' r⟫=⟪x, Z B⟫ := by
    rw [integral_eq_sub_of_hasDerivAt (f:=fun r => ⟪x, Z r⟫) (fun r _ => by simpa using (innerSL ℝ x).hasFDerivAt.comp_hasDerivAt r (hd r))
      (cZ'.intervalIntegrable _ _),hZ0,inner_zero_right,sub_zero]
  -- the identity `⟨x,D⟩∫χ=∫⟨x,E⟩-⟨x,Z(B)⟩-∫⟨x,KZ⟩`
  have pt : ∀ r,χ r*⟪x, D⟫=⟪x, Z' r+χ r • D+K (Z r)⟫-⟪x, Z' r⟫-⟪x, K (Z r)⟫ := by
    intro r; simp only [inner_add_right,inner_smul_right]; ring
  have id : (∫ r in (0)..B,χ r)*⟪x, D⟫=
      (∫ r in (0)..B,⟪x, Z' r+χ r • D+K (Z r)⟫)-⟪x, Z B⟫-∫ r in (0)..B,⟪x, K (Z r)⟫ := by
    rw [← integral_mul_const,← ftc,← integral_sub (cE.intervalIntegrable _ _) (cZ'.intervalIntegrable _ _),
      ← integral_sub ((cE.sub cZ').intervalIntegrable _ _) (cK.intervalIntegrable _ _)]
    exact integral_congr fun r _ => pt r
  -- the three bounds
  have b1 : |∫ r in (0)..B,⟪x, Z' r+χ r • D+K (Z r)⟫| ≤ e :=
    (abs_integral_le_integral_abs hB).trans hE
  have b2 : |⟪x, Z B⟫| ≤ ‖Λi x‖*a :=
    (inner_le_weighted hΛia hΛi _ _).trans (mul_le_mul_of_nonneg_left hZB (norm_nonneg _))
  have b3 : |∫ r in (0)..B,⟪x, K (Z r)⟫| ≤ B*(‖Λi (P (adjoint K x))‖*s) := by
    have h := norm_integral_le_of_norm_le_const (a:=0) (b:=B) (C:=‖Λi (P (adjoint K x))‖*s)
      (f:=fun r => ⟪x, K (Z r)⟫) (fun r hr => by
        have hr' : r ∈ Icc 0 B := by
          rw [uIoc_of_le hB] at hr; exact Ioc_subset_Icc_self hr
        show |⟪x, K (Z r)⟫| ≤ _
        rw [← adjoint_inner_left,← hPZ r hr',← hPa,adjoint_inner_right,hPa]
        exact (inner_le_weighted hΛia hΛi _ _).trans
          (mul_le_mul_of_nonneg_left (hZs r hr') (norm_nonneg _)))
    rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hB] at h
    linarith
  rw [← abs_mul,mul_comm,id]
  calc _ ≤ |(∫ r in (0)..B,⟪x, Z' r+χ r • D+K (Z r)⟫)-⟪x, Z B⟫|+|∫ r in (0)..B,⟪x, K (Z r)⟫| :=
        abs_sub _ _
    _ ≤ (|∫ r in (0)..B,⟪x, Z' r+χ r • D+K (Z r)⟫|+|⟪x, Z B⟫|)+|∫ r in (0)..B,⟪x, K (Z r)⟫| :=
        add_le_add (abs_sub _ _) le_rfl
    _ ≤ _ := by linarith

end SlabHeat3D.FiniteMin
