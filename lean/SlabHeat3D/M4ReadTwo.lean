import Mathlib

/-!
# M4: le:gr-read (ii), the three overlap cases

growing.tex, proof of Lemma le:gr-read (ii):

> Factor out the propagation of the unread legs. Let `r=|I∩J|`, `l` the
> input and `i` the output site; the overlapping legs give `r` entries
> `m_{il}(t)`. If both `I` and `J` have legs outside the overlap, read the
> non-overlapping `I`-legs, stack by `(i,l)`, multiply by one maximal entry
> and synthesize the non-overlapping `J`-legs at `l`; both the analysis and
> the synthesis operators are bounded. If only `I` has such legs then `r=2`;
> stack by `(i,l)` and sum over `l`, each row product having norm at most
> `Cϱ(t)`. If neither has, the kernel is an entrywise product of three
> entries and (i) applies.

Abstract forms, with `f_l` the input at site `l` and `g_i` the output at
site `i` (everything else — the unread legs, already propagated — is carried
in the Hilbert spaces):

* `stack_synth` (both have legs outside): `g_i=∑_lk_{il}S_l(A_if_l)`, with
  analysis `∑_i‖A_iv‖²≤α‖v‖²`, synthesis `‖∑_lS_lw_l‖²≤σ∑_l‖w_l‖²`, and
  `|k_{il}|≤κ`;
* `stack_sum` (only `I`): `g_i=∑_lk_{il}A_if_l` with `∑_lk_{il}²≤κ²`;
* `schur_sites` (neither): `g_i=∑_lk_{il}f_l` with absolute row and column
  sums at most `R`;
* `triple_row_sum`: a product of three entries, one at most `μ` and two with
  square sums at most `β`, has absolute row sums at most `μβ`;
* `row_tensor_synth`: the equal-site synthesis of two columns is bounded
  ("a row tensor product is a restriction of a tensor product").
-/

namespace SlabHeat3D.FiniteMin
open Finset
open scoped BigOperators RealInnerProductSpace

variable {ι Λ : Type*} [Fintype ι] [Fintype Λ]
variable {F Z G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Cauchy–Schwarz for a finite sum of vectors with weights. -/
theorem norm_sum_smul_sq_le (k : Λ → ℝ) (w : Λ → Z) :
    ‖∑ l,k l • w l‖^2 ≤ (∑ l,k l^2)*∑ l,‖w l‖^2 := by
  have h1 : ‖∑ l,k l • w l‖ ≤ ∑ l,|k l| *‖w l‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => by rw [norm_smul,Real.norm_eq_abs]))
  have h0 : 0 ≤ ∑ l,|k l| *‖w l‖ := Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => |k l|) (fun l => ‖w l‖)
  simp only [sq_abs] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- **Both `I` and `J` have legs outside the overlap.** -/
theorem stack_synth (A : ι → F →L[ℝ] Z) (S : Λ → Z →L[ℝ] G) (k : ι → Λ → ℝ) {α σ κ : ℝ}
    (hσ : 0 ≤ σ) (hA : ∀ v,∑ i,‖A i v‖^2 ≤ α*‖v‖^2) (hS : ∀ w : Λ → Z,‖∑ l,S l (w l)‖^2 ≤ σ*∑ l,‖w l‖^2)
    (hk : ∀ i l,|k i l| ≤ κ) (f : Λ → F) :
    ∑ i,‖∑ l,k i l • S l (A i (f l))‖^2 ≤ σ*κ^2*α*∑ l,‖f l‖^2 := by
  have step : ∀ i,‖∑ l,k i l • S l (A i (f l))‖^2 ≤ σ*(κ^2*∑ l,‖A i (f l)‖^2) := by
    intro i
    have e : ∑ l,k i l • S l (A i (f l))=∑ l,S l (k i l • A i (f l)) :=
      Finset.sum_congr rfl fun l _ => (map_smul _ _ _).symm
    rw [e]
    refine (hS _).trans (mul_le_mul_of_nonneg_left ?_ hσ)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    have h0 := abs_nonneg (k i l)
    have hk2 : |k i l|^2 ≤ κ^2 := pow_le_pow_left₀ h0 (hk i l) 2
    rw [sq_abs] at hk2
    exact mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
  calc ∑ i,‖∑ l,k i l • S l (A i (f l))‖^2 ≤ ∑ i,σ*(κ^2*∑ l,‖A i (f l)‖^2) := Finset.sum_le_sum fun i _ => step i
    _ = σ*κ^2*∑ l,∑ i,‖A i (f l)‖^2 := by rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm]; ring
    _ ≤ σ*κ^2*∑ l,α*‖f l‖^2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hA _)
        (mul_nonneg hσ (sq_nonneg _))
    _ = σ*κ^2*α*∑ l,‖f l‖^2 := by rw [← Finset.mul_sum]; ring

/-- **Only `I` has legs outside the overlap.** -/
theorem stack_sum (A : ι → F →L[ℝ] Z) (k : ι → Λ → ℝ) {α κ : ℝ}
    (hA : ∀ v,∑ i,‖A i v‖^2 ≤ α*‖v‖^2) (hk : ∀ i,∑ l,k i l^2 ≤ κ^2) (f : Λ → F) :
    ∑ i,‖∑ l,k i l • A i (f l)‖^2 ≤ κ^2*α*∑ l,‖f l‖^2 := by
  calc ∑ i,‖∑ l,k i l • A i (f l)‖^2 ≤ ∑ i,κ^2*∑ l,‖A i (f l)‖^2 :=
        Finset.sum_le_sum fun i _ => (norm_sum_smul_sq_le _ _).trans
          (mul_le_mul_of_nonneg_right (hk i) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = κ^2*∑ l,∑ i,‖A i (f l)‖^2 := by rw [← Finset.mul_sum,Finset.sum_comm]
    _ ≤ κ^2*∑ l,α*‖f l‖^2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hA _) (sq_nonneg _)
    _ = κ^2*α*∑ l,‖f l‖^2 := by rw [← Finset.mul_sum]; ring

/-- **Neither has legs outside the overlap**: Schur's test over the sites. -/
theorem schur_sites (k : ι → Λ → ℝ) {R R' : ℝ} (hR0 : 0 ≤ R)
    (hr : ∀ i,∑ l,|k i l| ≤ R) (hc : ∀ l,∑ i,|k i l| ≤ R') (f : Λ → F) :
    ∑ i,‖∑ l,k i l • f l‖^2 ≤ R*R'*∑ l,‖f l‖^2 := by
  have step : ∀ i,‖∑ l,k i l • f l‖^2 ≤ R*∑ l,|k i l| *‖f l‖^2 := by
    intro i
    have h := norm_sum_smul_sq_le (fun l => Real.sqrt |k i l|) (fun l => Real.sqrt |k i l| • (Real.sign (k i l)) • f l)
    have e : ∑ l,Real.sqrt |k i l| • Real.sqrt |k i l| • Real.sign (k i l) • f l=∑ l,k i l • f l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_smul,smul_smul,Real.mul_self_sqrt (abs_nonneg _)]
      congr 1
      rcases lt_trichotomy (k i l) 0 with h | h | h
      · rw [Real.sign_of_neg h,abs_of_neg h]; ring
      · simp [h]
      · rw [Real.sign_of_pos h,abs_of_pos h]; ring
    rw [e] at h
    refine h.trans ?_
    have s1 : ∑ l,Real.sqrt |k i l|^2=∑ l,|k i l| := Finset.sum_congr rfl fun l _ => Real.sq_sqrt (abs_nonneg _)
    have s2 : ∑ l,‖Real.sqrt |k i l| • Real.sign (k i l) • f l‖^2 ≤ ∑ l,|k i l| *‖f l‖^2 := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow,mul_pow,Real.sq_sqrt (abs_nonneg _)]
      have : |Real.sign (k i l)|^2 ≤ 1 := by
        rcases lt_trichotomy (k i l) 0 with h | h | h
        · simp [Real.sign_of_neg h]
        · simp [h]
        · simp [Real.sign_of_pos h]
      have := mul_le_mul_of_nonneg_left this (abs_nonneg (k i l))
      nlinarith [sq_nonneg ‖f l‖,mul_nonneg (abs_nonneg (k i l)) (sq_nonneg ‖f l‖)]
    rw [s1]
    exact mul_le_mul (hr i) s2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ((Finset.sum_nonneg fun l _ => abs_nonneg _).trans (hr i))
  calc ∑ i,‖∑ l,k i l • f l‖^2 ≤ ∑ i,R*∑ l,|k i l| *‖f l‖^2 := Finset.sum_le_sum fun i _ => step i
    _ = R*∑ l,(∑ i,|k i l|)*‖f l‖^2 := by
        rw [← Finset.mul_sum,Finset.sum_comm]; simp_rw [Finset.sum_mul]
    _ ≤ R*∑ l,R'*‖f l‖^2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hc l) (sq_nonneg _)) hR0
    _ = R*R'*∑ l,‖f l‖^2 := by rw [← Finset.mul_sum]; ring

/-- One maximal entry and two square sums: the absolute row sum of a product
of three entries. -/
theorem triple_row_sum (m1 m2 m3 : Λ → ℝ) {μ β : ℝ} (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (h1 : ∀ l,|m1 l| ≤ μ)
    (h2 : ∑ l,m2 l^2 ≤ β) (h3 : ∑ l,m3 l^2 ≤ β) : ∑ l,|m1 l*m2 l*m3 l| ≤ μ*β := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => |m2 l|) (fun l => |m3 l|)
  simp only [sq_abs] at cs
  have hs : ∑ l,|m2 l| *|m3 l| ≤ β := by
    have h0 : 0 ≤ ∑ l,|m2 l| *|m3 l| := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith [mul_le_mul h2 h3 (Finset.sum_nonneg fun l _ => sq_nonneg (m3 l)) hβ]
  calc ∑ l,|m1 l*m2 l*m3 l| = ∑ l,|m1 l| *(|m2 l| *|m3 l|) := by
        refine Finset.sum_congr rfl fun l _ => ?_; rw [abs_mul,abs_mul]; ring
    _ ≤ ∑ l,μ*(|m2 l| *|m3 l|) := Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_right (h1 l) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = μ*∑ l,|m2 l| *|m3 l| := by rw [Finset.mul_sum]
    _ ≤ μ*β := mul_le_mul_of_nonneg_left hs hμ

/-- One maximal entry and one square sum: the square row sum of a product of
two entries ("each row product having norm at most `Cϱ(t)`"). -/
theorem double_row_sq (m1 m2 : Λ → ℝ) {μ β : ℝ} (h1 : ∀ l,|m1 l| ≤ μ) (h2 : ∑ l,m2 l^2 ≤ β) :
    ∑ l,(m1 l*m2 l)^2 ≤ μ^2*β := by
  calc ∑ l,(m1 l*m2 l)^2 ≤ ∑ l,μ^2*m2 l^2 := Finset.sum_le_sum fun l _ => by
        rw [mul_pow,← sq_abs (m1 l)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h1 l) 2) (sq_nonneg _)
    _ = μ^2*∑ l,m2 l^2 := by rw [Finset.mul_sum]
    _ ≤ μ^2*β := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

end SlabHeat3D.FiniteMin
