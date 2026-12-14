import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # M3, Lemma gap-face, first assertion

In a transverse mode the eigenvalues of the exact stiffness are
`λ_j=h(-2cos θ_j)` (Lemma st-spec). For `t=|j-l|`,
`m=min(j+l+2,2N-j-l)` the paper states
`|√λ_j-√λ_l| ≥ c t m/N²` and `m ≥ t`, with the proof: "the lower bound on
`h'` and the angle spacing control the difference of the angles; the
difference of cosines also contains the sine of the half sum, which is
comparable to `m/N`; eigenvalues lie in a fixed positive compact interval."

Here the inputs from Lemma st-spec are explicit hypotheses of the lemma
(they are its conclusions, not extra assumptions on the model):
angle bounds `θ_j ≥ a(j+1)/N`, `π-θ_j ≥ a(N-j)/N`,
`|θ_j-θ_l| ≥ a|j-l|/N`, `0<θ_j<π`; `|h x-h y| ≥ κ|x-y|`; `0<λ_j ≤ Λ`.
-/

namespace SlabHeat3D
open Real

/-- `sin y ≥ (2/π)·min(y,π-y)` on `[0,π]` (Jordan). -/
theorem sin_ge_min {y : ℝ} (h0 : 0 ≤ y) (hπ : y ≤ π) : 2/π*min y (π-y) ≤ sin y := by
  rcases le_total y (π/2) with h | h
  · have := mul_le_sin h0 h
    calc 2/π*min y (π-y) ≤ 2/π*y := by
            apply mul_le_mul_of_nonneg_left (min_le_left _ _); positivity
      _ ≤ sin y := by linarith [show 2/π*y=2/π*y from rfl]
  · have h1 : 0 ≤ π-y := by linarith
    have h2 : π-y ≤ π/2 := by linarith
    have := mul_le_sin h1 h2
    rw [sin_pi_sub] at this
    calc 2/π*min y (π-y) ≤ 2/π*(π-y) := by
            apply mul_le_mul_of_nonneg_left (min_le_right _ _); positivity
      _ ≤ sin y := this

/-- `|cos α - cos β| ≥ (2/π²)·min(α+β,2π-α-β)·|α-β|` for angles in `[0,π]`. -/
theorem cos_sub_lower {α β : ℝ} (ha0 : 0 ≤ α) (haπ : α ≤ π) (hb0 : 0 ≤ β) (hbπ : β ≤ π) :
    2/π^2*(min (α+β) (2*π-α-β)*|α-β|) ≤ |cos α-cos β| := by
  have e : cos α-cos β= -2*sin ((α+β)/2)*sin ((α-β)/2) := by
    rw [cos_sub_cos]
  have s1 : 2/π*min ((α+β)/2) (π-(α+β)/2) ≤ sin ((α+β)/2) :=
    sin_ge_min (by linarith) (by linarith)
  have hd : |α-β|/2 ≤ π/2 := by
    rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)]
    exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  have s2 : 2/π*(|α-β|/2) ≤ |sin ((α-β)/2)| := by
    have := mul_le_sin (x:=|α-β|/2) (by positivity) hd
    have e2 : sin (|α-β|/2)=|sin ((α-β)/2)| := by
      rcases le_total 0 (α-β) with h | h
      · rw [abs_of_nonneg h,abs_of_nonneg]
        exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      · rw [abs_of_nonpos h,abs_of_nonpos,neg_div,sin_neg]
        exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    linarith
  have m2 : min ((α+β)/2) (π-(α+β)/2)=min (α+β) (2*π-α-β)/2 := by
    rw [show π-(α+β)/2=(2*π-α-β)/2 by ring,min_div_div_right (by norm_num : (0:ℝ) ≤ 2)]
  rw [e,abs_mul,abs_mul,abs_neg,abs_two,abs_of_nonneg (le_trans (by
      apply mul_nonneg (by positivity); apply le_min <;> linarith) s1)]
  rw [m2] at s1
  have hp : 0<π := pi_pos
  have hm : 0 ≤ min (α+β) (2*π-α-β) := le_min (by linarith) (by linarith)
  calc 2/π^2*(min (α+β) (2*π-α-β)*|α-β|)
      = 2*((2/π*(min (α+β) (2*π-α-β)/2))*(2/π*(|α-β|/2))) := by field_simp
    _ ≤ 2*(sin ((α+β)/2)*|sin ((α-β)/2)|) := by
        gcongr
        · exact le_trans (by positivity) s1
    _ = 2*sin ((α+β)/2)*|sin ((α-β)/2)| := by ring

/-- `m ≥ t`: for `j,l<N`, `|j-l| ≤ min(j+l+2, 2N-j-l)`. -/
theorem gap_face_m_ge_t {N j l : ℕ} (hj : j<N) (hl : l<N) :
    |(j:ℝ)-l| ≤ min ((j:ℝ)+l+2) (2*N-j-l) := by
  have hj' : (j:ℝ)+1 ≤ N := by exact_mod_cast hj
  have hl' : (l:ℝ)+1 ≤ N := by exact_mod_cast hl
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg _
  apply le_min <;> rw [abs_le] <;> constructor <;> linarith

/-- **Lemma gap-face**, first assertion:
`|√λ_j-√λ_l| ≥ c·t·m/N²` with `c` depending only on the constants of
Lemma st-spec, the lower bound on `h'` and the compact interval. -/
theorem gap_face_sqrt_spacing {N : ℕ} (hN : 0<N) {θ lam : ℕ → ℝ} {h : ℝ → ℝ} {a κ Λ : ℝ}
    (ha : 0<a) (hκ : 0<κ) (hΛ : 0<Λ)
    (θpos : ∀ j<N, 0 ≤ θ j) (θπ : ∀ j<N, θ j ≤ π)
    (low : ∀ j<N, a*((j:ℝ)+1)/N ≤ θ j) (high : ∀ j<N, a*((N:ℝ)-j)/N ≤ π-θ j)
    (spacing : ∀ j<N, ∀ l<N, a*|(j:ℝ)-l|/N ≤ |θ j-θ l|)
    (hh : ∀ x y, |h x-h y| ≥ κ*|x-y|)
    (hlam : ∀ j<N, lam j=h (-2*cos (θ j))) (lpos : ∀ j<N, 0<lam j) (lΛ : ∀ j<N, lam j ≤ Λ)
    {j l : ℕ} (hj : j<N) (hl : l<N) :
    κ*a^2/(π^2*sqrt Λ)*(|(j:ℝ)-l| *min ((j:ℝ)+l+2) (2*N-j-l))/(N:ℝ)^2 ≤
      |sqrt (lam j)-sqrt (lam l)| := by
  have Np : (0:ℝ)<N := by exact_mod_cast hN
  have hp := pi_pos
  set t := |(j:ℝ)-l|
  set m := min ((j:ℝ)+l+2) (2*N-j-l)
  have t0 : 0 ≤ t := abs_nonneg _
  have m0 : 0 ≤ m := le_trans t0 (gap_face_m_ge_t hj hl)
  -- sum of angles
  have sumlow : a*m/N ≤ min (θ j+θ l) (2*π-θ j-θ l) := by
    apply le_min
    · calc a*m/N ≤ a*((j:ℝ)+l+2)/N := by gcongr; exact min_le_left _ _
        _ = a*((j:ℝ)+1)/N+a*((l:ℝ)+1)/N := by ring
        _ ≤ θ j+θ l := add_le_add (low j hj) (low l hl)
    · calc a*m/N ≤ a*(2*N-j-l)/N := by gcongr; exact min_le_right _ _
        _ = a*((N:ℝ)-j)/N+a*((N:ℝ)-l)/N := by ring
        _ ≤ (π-θ j)+(π-θ l) := add_le_add (high j hj) (high l hl)
        _ = 2*π-θ j-θ l := by ring
  have cosl := cos_sub_lower (θpos j hj) (θπ j hj) (θpos l hl) (θπ l hl)
  have sp := spacing j hj l hl
  -- |cos θ_j - cos θ_l| ≥ 2/π²·(a m/N)·(a t/N)
  have c1 : 2/π^2*((a*m/N)*(a*t/N)) ≤ |cos (θ j)-cos (θ l)| := by
    refine le_trans ?_ cosl
    gcongr
    exact le_trans (by positivity) sumlow
  -- |λ_j - λ_l| ≥ 2κ |cos - cos|
  have dl : 2*κ*|cos (θ j)-cos (θ l)| ≤ |lam j-lam l| := by
    rw [hlam j hj,hlam l hl]
    have := hh (-2*cos (θ j)) (-2*cos (θ l))
    have e : |-2*cos (θ j)-(-2*cos (θ l))|=2*|cos (θ j)-cos (θ l)| := by
      rw [show -2*cos (θ j)-(-2*cos (θ l))=(-2)*(cos (θ j)-cos (θ l)) by ring,abs_mul]; norm_num
    rw [e] at this; linarith
  -- |√a-√b| = |a-b|/(√a+√b) ≥ |a-b|/(2√Λ)
  have sj := sqrt_pos.mpr (lpos j hj)
  have sl := sqrt_pos.mpr (lpos l hl)
  have sΛ : sqrt (lam j)+sqrt (lam l) ≤ 2*sqrt Λ := by
    have := sqrt_le_sqrt (lΛ j hj); have := sqrt_le_sqrt (lΛ l hl); linarith
  have key : |lam j-lam l|=|sqrt (lam j)-sqrt (lam l)| * (sqrt (lam j)+sqrt (lam l)) := by
    rw [← abs_of_pos (add_pos sj sl),← abs_mul]
    congr 1
    rw [show (sqrt (lam j)-sqrt (lam l))*(sqrt (lam j)+sqrt (lam l))=
      sqrt (lam j)^2-sqrt (lam l)^2 by ring,sq_sqrt (lpos j hj).le,sq_sqrt (lpos l hl).le]
  have sΛp : 0<sqrt Λ := sqrt_pos.mpr hΛ
  have chain : 2*κ*(2/π^2*((a*m/N)*(a*t/N))) ≤
      |sqrt (lam j)-sqrt (lam l)| * (2*sqrt Λ) := by
    calc 2*κ*(2/π^2*((a*m/N)*(a*t/N))) ≤ 2*κ*|cos (θ j)-cos (θ l)| := by gcongr
      _ ≤ |lam j-lam l| := dl
      _ = |sqrt (lam j)-sqrt (lam l)| * (sqrt (lam j)+sqrt (lam l)) := key
      _ ≤ |sqrt (lam j)-sqrt (lam l)| * (2*sqrt Λ) := by gcongr
  have lhs : κ*a^2/(π^2*sqrt Λ)*(t*m)/(N:ℝ)^2=
      (2*κ*(2/π^2*((a*m/N)*(a*t/N))))/(2*sqrt Λ)/2 := by
    field_simp
  rw [lhs,div_le_iff₀ (by norm_num : (0:ℝ)<2),div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg (sqrt (lam j)-sqrt (lam l)),
    show 0 ≤ 2*κ*(2/π^2*((a*m/N)*(a*t/N))) by positivity]

end SlabHeat3D
