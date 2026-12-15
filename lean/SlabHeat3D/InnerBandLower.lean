import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # M3, (stable): the interior band is bounded below on the invariants

Paper (proof of (stable), last step): "For nonzero smooth `ψ` supported in
`(-1,1)` the two interior cutoffs give the multiplier `ψ(-2cos k₁)²` in the
limit `p→0`. This multiplier is bounded below in norm on the unit sphere
of the two-dimensional invariant space, since its basis functions are
independent on any open set."

Quantitative form on a finite grid: if the weight `w` is at least `c₀` on
two sets `A`, `B`, each carrying at least the fraction `φ` of the points,
and `r=Ω⁻¹` differs by at least `δ` between them, then
`∑ w|a+b r|² ≥ λ|K|(|a|²+|b|²)` with `λ` depending only on `c₀,φ,δ` and
`sup|r|`.
-/

namespace SlabHeat3D
open Finset

variable {K : Type*} [Fintype K]

theorem two_point_lower (a b : ℂ) (x y : ℝ) :
    ‖b‖^2*(x-y)^2/2 ≤ ‖a+b*x‖^2+‖a+b*y‖^2 := by
  have e : b*((x-y:ℝ):ℂ)=(a+b*x)-(a+b*y) := by push_cast; ring
  have n1 : ‖b‖*|x-y|=‖(a+b*x)-(a+b*y)‖ := by
    rw [←e,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have t := norm_sub_le (a+b*(x:ℂ)) (a+b*(y:ℂ))
  have : (‖b‖*|x-y|)^2 ≤ 2*(‖a+b*x‖^2+‖a+b*y‖^2) := by
    rw [n1]; nlinarith [sq_nonneg (‖a+b*(x:ℂ)‖-‖a+b*(y:ℂ)‖),norm_nonneg ((a+b*(x:ℂ))-(a+b*(y:ℂ)))]
  rw [mul_pow,sq_abs] at this
  linarith

theorem one_point_lower (a b : ℂ) (x R : ℝ) (hx : |x| ≤ R) :
    ‖a‖^2/2-‖b‖^2*R^2 ≤ ‖a+b*x‖^2 := by
  have : ‖a‖ ≤ ‖a+b*x‖+‖b‖*R := by
    calc ‖a‖=‖(a+b*x)-b*x‖ := by ring_nf
      _ ≤ ‖a+b*x‖+‖b*(x:ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖a+b*x‖+‖b‖*R := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]; gcongr
  have h0 : 0 ≤ ‖b‖*R := mul_nonneg (norm_nonneg _) ((abs_nonneg x).trans hx)
  nlinarith [sq_nonneg (‖a+b*(x:ℂ)‖-‖b‖*R),norm_nonneg a]

/-- The lower constant; it depends only on `c₀,φ,δ,R`. -/
noncomputable def bandConst (c₀ φ δ R : ℝ) : ℝ :=
  c₀*min (φ^3*δ^2) (φ^4*δ^4)/(4*(2*R^2+φ^2*δ^2))

theorem bandConst_pos {c₀ φ δ R : ℝ} (c0 : 0<c₀) (φ0 : 0<φ) (δ0 : 0<δ) : 0<bandConst c₀ φ δ R := by
  unfold bandConst
  have : 0<min (φ^3*δ^2) (φ^4*δ^4) := lt_min (by positivity) (by positivity)
  positivity

/-- **The invariant space is seen by a band.** -/
theorem band_invariant_lower (w r : K → ℝ) (hw : ∀ k,0 ≤ w k) {A B : Finset K}
    {c₀ φ δ R : ℝ} (c0 : 0<c₀) (φ0 : 0<φ) (φ1 : φ ≤ 1) (δ0 : 0<δ) (hR : ∀ k,|r k| ≤ R)
    (hA : ∀ k ∈ A,c₀ ≤ w k) (hB : ∀ k ∈ B,c₀ ≤ w k) (hAB : Disjoint A B)
    (fA : φ*Fintype.card K ≤ A.card) (fB : φ*Fintype.card K ≤ B.card)
    (sep : ∀ x ∈ A,∀ y ∈ B,δ ≤ |r x-r y|) (a b : ℂ) :
    bandConst c₀ φ δ R*Fintype.card K*(‖a‖^2+‖b‖^2) ≤ ∑ k,w k*‖a+b*r k‖^2 := by
  classical
  have ακ : (A.card:ℝ) ≤ Fintype.card K := by exact_mod_cast card_le_univ A
  have βκ : (B.card:ℝ) ≤ Fintype.card K := by exact_mod_cast card_le_univ B
  set q : K → ℝ := fun k => ‖a+b*r k‖^2
  have q0 : ∀ k,0 ≤ q k := fun k => sq_nonneg _
  set κ : ℝ := (Fintype.card K:ℝ)
  have κ0 : 0 ≤ κ := Nat.cast_nonneg _
  rcases κ0.eq_or_lt with h|κpos
  · rw [←h,mul_zero,zero_mul]
    exact sum_nonneg fun k _ => mul_nonneg (hw k) (q0 k)
  set α : ℝ := (A.card:ℝ)
  set β : ℝ := (B.card:ℝ)
  have αpos : 0<α := lt_of_lt_of_le (by positivity) fA
  obtain ⟨k₀,hk₀⟩ : A.Nonempty := by
    rw [←card_pos]; have : (0:ℝ)<(A.card:ℝ) := αpos; exact_mod_cast this
  have R0 : 0 ≤ R := (abs_nonneg _).trans (hR k₀)
  -- the band part of the sum
  set T := ∑ k ∈ A,q k+∑ k ∈ B,q k
  have hT : c₀*T ≤ ∑ k,w k*q k := by
    have e : ∑ k ∈ A ∪ B,w k*q k ≤ ∑ k,w k*q k :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => mul_nonneg (hw k) (q0 k)
    rw [sum_union hAB] at e
    have eA : c₀*∑ k ∈ A,q k ≤ ∑ k ∈ A,w k*q k := by
      rw [mul_sum]; exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hA k hk) (q0 k)
    have eB : c₀*∑ k ∈ B,q k ≤ ∑ k ∈ B,w k*q k := by
      rw [mul_sum]; exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hB k hk) (q0 k)
    simp only [T,mul_add]; linarith
  -- separation: `T ≥ φ²κ‖b‖²δ²/2`
  have pair : α*β*(‖b‖^2*δ^2/2) ≤ β*∑ k ∈ A,q k+α*∑ k ∈ B,q k := by
    have : ∑ x ∈ A,∑ y ∈ B,‖b‖^2*δ^2/2 ≤ ∑ x ∈ A,∑ y ∈ B,(q x+q y) := by
      refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
      have l := two_point_lower a b (r x) (r y)
      have : δ^2 ≤ (r x-r y)^2 := by
        rw [←sq_abs (r x-r y)]; exact pow_le_pow_left₀ δ0.le (sep x hx y hy) 2
      calc ‖b‖^2*δ^2/2 ≤ ‖b‖^2*(r x-r y)^2/2 := by gcongr
        _ ≤ q x+q y := l
    have e1 : ∑ x ∈ A,∑ y ∈ B,(q x+q y)=β*∑ k ∈ A,q k+α*∑ k ∈ B,q k := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]; rfl
    have e2 : ∑ x ∈ A,∑ y ∈ B,‖b‖^2*δ^2/2=α*β*(‖b‖^2*δ^2/2) := by
      simp only [sum_const,nsmul_eq_mul]; ring
    linarith
  have X : φ^2*κ*(‖b‖^2*δ^2/2) ≤ T := by
    have sA : 0 ≤ ∑ k ∈ A,q k := sum_nonneg fun k _ => q0 k
    have sB : 0 ≤ ∑ k ∈ B,q k := sum_nonneg fun k _ => q0 k
    have h1 : β*∑ k ∈ A,q k+α*∑ k ∈ B,q k ≤ κ*T := by
      simp only [T]; nlinarith
    have h2 : φ*κ*(φ*κ)*(‖b‖^2*δ^2/2) ≤ α*β*(‖b‖^2*δ^2/2) := by
      have : 0 ≤ ‖b‖^2*δ^2/2 := by positivity
      have : φ*κ*(φ*κ) ≤ α*β := mul_le_mul fA fB (by positivity) αpos.le
      nlinarith
    have : κ*(φ^2*κ*(‖b‖^2*δ^2/2)) ≤ κ*T := by nlinarith
    exact le_of_mul_le_mul_left this κpos
  -- the constant mode: `T ≥ φκ‖a‖²/2-κR²‖b‖²`
  have Y : φ*κ*(‖a‖^2/2)-κ*(‖b‖^2*R^2) ≤ T := by
    have sB : 0 ≤ ∑ k ∈ B,q k := sum_nonneg fun k _ => q0 k
    have : ∑ k ∈ A,(‖a‖^2/2-‖b‖^2*R^2) ≤ ∑ k ∈ A,q k :=
      sum_le_sum fun k _ => one_point_lower a b (r k) R (hR k)
    rw [sum_const,nsmul_eq_mul] at this
    have na : 0 ≤ ‖a‖^2/2 := by positivity
    have nb : 0 ≤ ‖b‖^2*R^2 := by positivity
    have : φ*κ*(‖a‖^2/2) ≤ α*(‖a‖^2/2) := mul_le_mul_of_nonneg_right fA na
    have : α*(‖b‖^2*R^2) ≤ κ*(‖b‖^2*R^2) := mul_le_mul_of_nonneg_right ακ nb
    simp only [T]; linarith
  -- combine with `ε=φ²δ²/(2(2R²+φ²δ²))`
  set D := 2*R^2+φ^2*δ^2
  have D0 : 0<D := by positivity
  set ε := φ^2*δ^2/(2*D)
  have ε0 : 0 ≤ ε := by positivity
  have ε1 : ε ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg R]
  have comb : ε*(φ*κ*(‖a‖^2/2)-κ*(‖b‖^2*R^2))+(1-ε)*(φ^2*κ*(‖b‖^2*δ^2/2)) ≤ T := by
    have := mul_le_mul_of_nonneg_left Y ε0
    have := mul_le_mul_of_nonneg_left X (show 0 ≤ 1-ε by linarith)
    linarith
  have m1 : min (φ^3*δ^2) (φ^4*δ^4) ≤ φ^3*δ^2 := min_le_left _ _
  have m2 : min (φ^3*δ^2) (φ^4*δ^4) ≤ φ^4*δ^4 := min_le_right _ _
  have ca : min (φ^3*δ^2) (φ^4*δ^4)/(4*D) ≤ ε*φ/2 := by
    simp only [ε]; rw [div_le_iff₀ (by positivity)]
    have : ε*φ/2*(4*D)=φ^3*δ^2 := by simp only [ε]; field_simp; ring
    simp only [ε] at this; rw [this]; exact m1
  have cb : min (φ^3*δ^2) (φ^4*δ^4)/(4*D) ≤ (1-ε)*φ^2*δ^2/2-ε*R^2 := by
    have : (1-ε)*φ^2*δ^2/2-ε*R^2=φ^2*δ^2/4 := by
      simp only [ε,D]; field_simp; ring
    rw [this,div_le_iff₀ (by positivity)]
    have : φ^2*δ^2 ≤ D := by simp only [D]; nlinarith [sq_nonneg R]
    have : φ^4*δ^4 ≤ φ^2*δ^2/4*(4*D) := by nlinarith [sq_nonneg (φ*δ)]
    linarith
  have L : min (φ^3*δ^2) (φ^4*δ^4)/(4*D)*κ*(‖a‖^2+‖b‖^2) ≤ T := by
    have na : 0 ≤ ‖a‖^2 := sq_nonneg _
    have nb : 0 ≤ ‖b‖^2 := sq_nonneg _
    have e : ε*(φ*κ*(‖a‖^2/2)-κ*(‖b‖^2*R^2))+(1-ε)*(φ^2*κ*(‖b‖^2*δ^2/2))=
        κ*(ε*φ/2*‖a‖^2+((1-ε)*φ^2*δ^2/2-ε*R^2)*‖b‖^2) := by ring
    rw [e] at comb
    have h1 := mul_le_mul_of_nonneg_right ca na
    have h2 := mul_le_mul_of_nonneg_right cb nb
    have : min (φ^3*δ^2) (φ^4*δ^4)/(4*D)*(‖a‖^2+‖b‖^2) ≤
        ε*φ/2*‖a‖^2+((1-ε)*φ^2*δ^2/2-ε*R^2)*‖b‖^2 := by linarith
    have := mul_le_mul_of_nonneg_left this κ0
    linarith
  calc bandConst c₀ φ δ R*κ*(‖a‖^2+‖b‖^2)=c₀*(min (φ^3*δ^2) (φ^4*δ^4)/(4*D)*κ*(‖a‖^2+‖b‖^2)) := by
        simp only [bandConst,D]; ring
    _ ≤ c₀*T := mul_le_mul_of_nonneg_left L c0.le
    _ ≤ _ := hT

end SlabHeat3D
