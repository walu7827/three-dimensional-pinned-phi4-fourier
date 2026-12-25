import SlabHeat3D.M4Concrete
import SlabHeat3D.M4ReadBack

/-!
# M4: (weak) on one slab from a test read back onto the microscopic equation

technical.tex, end of the proof of (weak): "To return to the microscopic equation write
`Z_pol=∑_iO_{j_i}Z_i∈W` […] On the right the endpoint is exponentially small in `k` in the positive
weighted norm, and the integral is bounded by `CB_*‖y‖_-‖F‖`. Divide by `B_*∫_0^1χ_0` and choose `b>0`
sufficiently small. This proves (weak)."

`weakAt_of_test`: if for every quadratic `F` there is a test `Z_pol(r)∈W` with `Z_pol(0)=0`,
`|∫χ|\ge ι`, `‖Z_pol(B)‖_+\le a‖F‖`, `\sup‖Z_pol‖_+\le s‖F‖` and the error integral
`∫|⟨x,Z_pol'+χD_F+𝒦Z_pol⟩|\le e‖F‖‖x‖_-`, then `WeakAt` holds with `δ=(a+e)/(Bs)`, `C_0=Bs/ι`
(`read_back` with `Λ`, `Λ^{-1}`, `Π_W` of `M4Concrete`). What remains of (weak) is the construction of
this test from the finite recursion and its bounds.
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
local notation "GR" => grV (n:=n) (M:=M) hν hg hε

theorem weak_alg {ι B s a e d I u v f : ℝ} (hι : 0<ι) (hBs : 0<B*s) (hf : 0 ≤ f) (hd : 0 ≤ d)
    (hI : ι ≤ I) (h : d*I ≤ u*(a*f)+B*(v*(s*f))+e*f*u) : d ≤ B*s/ι*f*((a+e)/(B*s)*u+v) := by
  have h1 := mul_le_mul_of_nonneg_left hI hd
  have key : d*ι ≤ f*((a+e)*u+B*s*v) := by nlinarith
  have e : B*s/ι*f*((a+e)/(B*s)*u+v)=f*((a+e)*u+B*s*v)/ι := by
    generalize B*s=p at hBs ⊢
    field_simp
  rw [e,le_div_iff₀ hι]; exact key

set_option maxHeartbeats 2000000 in
/-- **(weak) on one slab from a read-back test.** -/
theorem weakAt_of_test (m : ℕ) (c : ℝ) {B ι a s e : ℝ} (hB : 0 ≤ B) (hι : 0<ι) (hBs : 0<B*s)
    (htest : ∀ F : PS (2*(m+1)),PI2 (m+1) (Nat.le_add_left 1 m) F=F →
      ∃ (χ : ℝ → ℝ) (Z Z' : ℝ → PS (2*(m+1))),Continuous χ ∧ Continuous Z' ∧ (∀ r,HasDerivAt Z (Z' r) r) ∧
        Z 0=0 ∧ (∀ r ∈ Icc 0 B,PW m (Z r)=Z r) ∧ ι ≤ |∫ r in (0)..B,χ r| ∧
        ‖LAM m c (Z B)‖ ≤ a*‖F‖ ∧ (∀ r ∈ Icc 0 B,‖LAM m c (Z r)‖ ≤ s*‖F‖) ∧
        ∀ x : PS (2*(m+1)),∫ r in (0)..B,|⟪x,Z' r+χ r • (KG (m+1) F-KEV (m+1) (Nat.le_add_left 1 m)
          (effectiveMatrix hν hg hε hs) F)+KG (m+1) (Z r)⟫_ℝ| ≤ e*‖F‖*‖LAMI m c x‖) :
    WeakAt (n:=n) (M:=M) hν hg hε hs m c ((a+e)/(B*s)) (B*s/ι) := by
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
  exact weak_alg hι hBs (norm_nonneg F) (abs_nonneg _) hι' h

end SlabHeat3D
