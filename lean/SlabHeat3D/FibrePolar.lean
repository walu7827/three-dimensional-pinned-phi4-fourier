import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # M3, Lemma le:fibre: polarization splitting

Paper (proof of Lemma le:fibre): "Same polarizations have frequency sum at
least two, so their norm tends to zero … and `(J₁+J₂)u=o(1)` gives the
second."

In the polarization basis `e_s`, the rotation `J` acts on a leg of
polarization `s` at wave vector `k` by `i s Ω(k)`. So `J₁+J₂` multiplies
the `(s₁,s₂)` entry at `(k,q)` by `i(s₁Ω(k)+s₂Ω(q))`. With `Ω ≥ 1`, the
same-polarization entries are controlled by a quarter of `‖(J₁+J₂)u‖²`,
and `(Ω(k)-Ω(q))` times the opposite-polarization entries by
`‖(J₁+J₂)u‖²`.
-/

namespace SlabHeat3D
open Finset

variable {K : Type*} [Fintype K]

/-- The sign of a polarization. -/
def polSign (s : Bool) : ℝ := if s then 1 else -1

/-- The multiplier of `J₁+J₂` on the `(s₁,s₂)` entry at `(k,q)`. -/
noncomputable def jMult (Ω : K → ℝ) (s₁ s₂ : Bool) (k q : K) : ℂ :=
  Complex.I*((polSign s₁*Ω k+polSign s₂*Ω q:ℝ):ℂ)

theorem jMult_norm (Ω : K → ℝ) (s₁ s₂ : Bool) (k q : K) :
    ‖jMult Ω s₁ s₂ k q‖=|polSign s₁*Ω k+polSign s₂*Ω q| := by
  rw [jMult,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

/-- **Same polarizations vanish**: frequency sum at least two. -/
theorem same_polar_le {Ω : K → ℝ} (h1 : ∀ k,1 ≤ Ω k) (f : Bool → Bool → K → K → ℂ) :
    ∑ s : Bool,∑ k,∑ q,‖f s s k q‖^2 ≤
      (1/4)*∑ s₁ : Bool,∑ s₂ : Bool,∑ k,∑ q,‖jMult Ω s₁ s₂ k q*f s₁ s₂ k q‖^2 := by
  have pt (s : Bool) (k q : K) : ‖f s s k q‖^2 ≤ (1/4)*‖jMult Ω s s k q*f s s k q‖^2 := by
    rw [norm_mul,mul_pow,jMult_norm]
    have : 2 ≤ |polSign s*Ω k+polSign s*Ω q| := by
      have a := h1 k; have b := h1 q
      cases s <;> simp [polSign] <;> [rw [abs_of_nonpos (by linarith)]; rw [abs_of_nonneg (by linarith)]]
        <;> linarith
    have : 4 ≤ |polSign s*Ω k+polSign s*Ω q|^2 := by nlinarith
    nlinarith [sq_nonneg ‖f s s k q‖]
  calc ∑ s : Bool,∑ k,∑ q,‖f s s k q‖^2
      ≤ ∑ s : Bool,∑ k,∑ q,(1/4)*‖jMult Ω s s k q*f s s k q‖^2 :=
        sum_le_sum fun s _ => sum_le_sum fun k _ => sum_le_sum fun q _ => pt s k q
    _ = (1/4)*∑ s : Bool,∑ k,∑ q,‖jMult Ω s s k q*f s s k q‖^2 := by
        simp only [mul_sum]
    _ ≤ _ := by
        gcongr with s
        have : ∀ s₂ : Bool,0 ≤ ∑ k,∑ q,‖jMult Ω s s₂ k q*f s s₂ k q‖^2 :=
          fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
        exact single_le_sum (f:=fun s₂ => ∑ k,∑ q,‖jMult Ω s s₂ k q*f s s₂ k q‖^2)
          (fun s₂ _ => this s₂) (mem_univ s)

/-- **Opposite polarizations**: `(Ω(k)-Ω(q))f` is controlled by `(J₁+J₂)u`. -/
theorem opp_polar_le (Ω : K → ℝ) (f : Bool → Bool → K → K → ℂ) :
    ∑ s : Bool,∑ k,∑ q,‖((Ω k-Ω q:ℝ):ℂ)*f s (!s) k q‖^2 ≤
      ∑ s₁ : Bool,∑ s₂ : Bool,∑ k,∑ q,‖jMult Ω s₁ s₂ k q*f s₁ s₂ k q‖^2 := by
  have pt (s : Bool) (k q : K) :
      ‖((Ω k-Ω q:ℝ):ℂ)*f s (!s) k q‖^2=‖jMult Ω s (!s) k q*f s (!s) k q‖^2 := by
    rw [norm_mul,norm_mul,jMult_norm,Complex.norm_real,Real.norm_eq_abs]
    cases s <;> simp [polSign] <;> [rw [show -Ω k+Ω q=-(Ω k-Ω q) by ring,abs_neg]; skip]
      <;> ring_nf
  simp_rw [pt]
  gcongr with s
  have : ∀ s₂ : Bool,0 ≤ ∑ k,∑ q,‖jMult Ω s s₂ k q*f s s₂ k q‖^2 :=
    fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  exact single_le_sum (f:=fun s₂ => ∑ k,∑ q,‖jMult Ω s s₂ k q*f s s₂ k q‖^2)
    (fun s₂ _ => this s₂) (mem_univ (!s))

end SlabHeat3D
