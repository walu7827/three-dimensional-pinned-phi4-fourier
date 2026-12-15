import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round

/-! # M3, Lemma le:return-positive: counting small mismatch

Paper (proof of Lemma le:return-positive): "For `|p|≥η` one has
`|Ω(k)-Ω(p-k)|≥c|sin(p₁/2) sin(k₁-p₁/2)|`, so the relative number of grid
points with mismatch at most `d` is `C_η d+C/N`."

On the normal grid `k₁=2πj/N` the angles with `|sin(k₁-a)|≤δ` number at
most `3Nδ+5`.
-/

namespace SlabHeat3D
open Finset Real

/-- Jordan: `|sin y| ≥ (2/π)|y|` for `|y|≤π/2`. -/
theorem abs_sin_ge {y : ℝ} (hy : |y| ≤ π/2) : 2/π*|y| ≤ |sin y| := by
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h] at hy ⊢
    exact (mul_le_sin h hy).trans (le_abs_self _)
  · rw [abs_of_nonpos h] at hy ⊢
    have := mul_le_sin (neg_nonneg.2 h) hy
    rw [sin_neg] at this
    exact this.trans (neg_le_abs _)

/-- Distance to `πℤ` is controlled by `|sin|`. -/
theorem near_pi_int (x : ℝ) : |x-round (x/π)*π| ≤ π/2*|sin x| := by
  have pi0 := pi_pos
  set m := round (x/π)
  have hm : |x/π-m| ≤ 1/2 := abs_sub_round _
  have e : x-m*π=π*(x/π-m) := by field_simp
  have hy : |x-m*π| ≤ π/2 := by
    rw [e,abs_mul,abs_of_pos pi0]; nlinarith
  have s := abs_sin_ge hy
  rw [sin_sub_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul] at s
  rw [div_mul_eq_mul_div,div_le_iff₀ pi0] at s
  linarith

/-- Naturals in a real interval of length `w` number at most `w+1`. -/
theorem nat_interval_card (N : ℕ) (L w : ℝ) (hw : 0 ≤ w) :
    (((range N).filter fun j : ℕ => L ≤ (j:ℝ) ∧ (j:ℝ) ≤ L+w).card:ℝ) ≤ w+1 := by
  set S := (range N).filter fun j : ℕ => L ≤ (j:ℝ) ∧ (j:ℝ) ≤ L+w
  have sub : S.image (fun j : ℕ => (j:ℤ)) ⊆ Icc ⌈L⌉ ⌊L+w⌋ := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.1 hz
    obtain ⟨-,h1,h2⟩ := (mem_filter.1 hj)
    rw [mem_Icc]
    exact ⟨Int.ceil_le.2 (by exact_mod_cast h1),Int.le_floor.2 (by exact_mod_cast h2)⟩
  have c1 : S.card=(S.image fun j : ℕ => (j:ℤ)).card :=
    (card_image_of_injective _ (fun a b h => by exact_mod_cast h)).symm
  have c2 := card_le_card sub
  rw [Int.card_Icc] at c2
  rw [c1]
  by_cases h : ⌈L⌉ ≤ ⌊L+w⌋+1
  · have : ((⌊L+w⌋+1-⌈L⌉).toNat:ℝ)=((⌊L+w⌋+1-⌈L⌉:ℤ):ℝ) := by
      rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    calc ((S.image fun j : ℕ => (j:ℤ)).card:ℝ) ≤ ((⌊L+w⌋+1-⌈L⌉).toNat:ℝ) := by exact_mod_cast c2
      _ = (⌊L+w⌋:ℝ)+1-⌈L⌉ := by rw [this]; push_cast; ring
      _ ≤ w+1 := by linarith [Int.floor_le (L+w),Int.le_ceil L]
  · have : (⌊L+w⌋+1-⌈L⌉).toNat=0 := Int.toNat_eq_zero.2 (by omega)
    rw [this] at c2
    have : (S.image fun j : ℕ => (j:ℤ)).card=0 := by omega
    rw [this]; push_cast; linarith

/-- **Grid angles of small `|sin(k₁-a)|` are few.** -/
theorem small_sin_count (N : ℕ) (hN : 0<N) (a δ : ℝ) (hδ : 0 ≤ δ) :
    (((range N).filter fun j : ℕ => |sin (2*π*j/N-a)| ≤ δ).card:ℝ) ≤ 3*N*δ+5 := by
  have pi0 := pi_pos
  have N0 : (0:ℝ)<N := by exact_mod_cast hN
  set m₀ : ℤ := ⌊-a/π⌋-1
  set I := Icc m₀ (m₀+4)
  -- the piece for the multiple `mπ`
  let piece (m : ℤ) := (range N).filter fun j : ℕ =>
    N*(a+m*π-π/2*δ)/(2*π) ≤ (j:ℝ) ∧ (j:ℝ) ≤ N*(a+m*π-π/2*δ)/(2*π)+N*δ/2
  have sub : ((range N).filter fun j : ℕ => |sin (2*π*j/N-a)| ≤ δ) ⊆ I.biUnion piece := by
    intro j hj
    obtain ⟨hjN,hs⟩ := mem_filter.1 hj
    set x := 2*π*j/N-a
    set m := round (x/π)
    have d := (near_pi_int x).trans (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [abs_le] at d
    have jN : (j:ℝ) < N := by exact_mod_cast mem_range.1 hjN
    have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have x0 : -a ≤ x := by
      have : 0 ≤ 2*π*j/N := by positivity
      linarith
    have x1 : x < 2*π-a := by
      have : 2*π*j/N<2*π := by rw [div_lt_iff₀ N0]; nlinarith
      linarith
    have r := abs_sub_round (x/π)
    rw [abs_le] at r
    have xm : x/π-1/2 ≤ m ∧ (m:ℝ) ≤ x/π+1/2 := ⟨by linarith,by linarith⟩
    have fl := Int.floor_le (-a/π)
    have fl' := Int.lt_floor_add_one (-a/π)
    have xa : -a/π ≤ x/π := div_le_div_of_nonneg_right x0 pi0.le
    have xb : x/π < (2*π-a)/π := div_lt_div_of_pos_right x1 pi0
    have xb' : (2*π-a)/π=2+(-a/π) := by field_simp; ring
    have m0e : ((m₀:ℤ):ℝ)=(⌊-a/π⌋:ℝ)-1 := by simp [m₀]
    refine mem_biUnion.2 ⟨m,?_,?_⟩
    · rw [mem_Icc]; constructor
      · have : (m₀:ℝ)<m := by rw [m0e]; linarith
        exact_mod_cast this.le
      · have : (m:ℝ)<m₀+5 := by rw [m0e]; linarith
        have : m<m₀+5 := by exact_mod_cast this
        omega
    · refine mem_filter.2 ⟨hjN,?_,?_⟩
      · rw [div_le_iff₀ (by positivity)]
        have : 2*π*j=N*(x+a) := by simp only [x]; field_simp; ring
        nlinarith
      · have : (j:ℝ)=N*(x+a)/(2*π) := by simp only [x]; field_simp; ring
        rw [this,show N*(a+m*π-π/2*δ)/(2*π)+N*δ/2=N*(a+m*π+π/2*δ)/(2*π) by field_simp; ring]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith
  have c := card_le_card sub
  have c2 := card_biUnion_le (s:=I) (t:=piece)
  have each (m : ℤ) : ((piece m).card:ℝ) ≤ N*δ/2+1 :=
    nat_interval_card N _ _ (by positivity)
  have Ic : I.card=5 := by
    simp only [I,Int.card_Icc]; rw [show m₀+4+1-m₀=5 by ring]; rfl
  calc (((range N).filter fun j : ℕ => |sin (2*π*j/N-a)| ≤ δ).card:ℝ) ≤ ∑ m ∈ I,((piece m).card:ℝ) := by
        exact_mod_cast c.trans c2
    _ ≤ ∑ _m ∈ I,(N*δ/2+1) := sum_le_sum fun m _ => each m
    _ ≤ 3*N*δ+5 := by rw [sum_const,Ic]; simp; nlinarith

end SlabHeat3D
