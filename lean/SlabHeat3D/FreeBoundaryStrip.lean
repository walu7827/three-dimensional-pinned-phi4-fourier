import SlabHeat3D.BulkRootBounds
namespace SlabHeat3D
open Complex
noncomputable section

private theorem cubic_lower {m d D L η : ℝ} (hm : 0<m) (hmd : m≤d) (hdD : d≤D)
    {z : ℂ} (hl : ‖z‖≤L) (strip : |z.re|≤η) (gap : η*(4*L^2+D)≤m/2) :
    m/2≤‖z^3+(d:ℂ)*z-d‖ := by
  have x := (Complex.abs_re_le_norm z).trans hl
  have y := (Complex.abs_im_le_norm z).trans hl
  have x2 : z.re^2≤L^2 := sq_le_sq' (abs_le.mp x).1 (abs_le.mp x).2
  have y2 : z.im^2≤L^2 := sq_le_sq' (abs_le.mp y).1 (abs_le.mp y).2
  have part : |z.re^2-3*z.im^2+d|≤4*L^2+D := abs_le.mpr ⟨by nlinarith only [x2,y2,hm,hmd,hdD,sq_nonneg L,sq_nonneg z.re],by nlinarith only [x2,hdD,sq_nonneg z.im,sq_nonneg L]⟩
  have pr := mul_le_mul strip part (abs_nonneg _) ((abs_nonneg _).trans strip)
  rw [←abs_mul] at pr
  have realpart : (z^3+(d:ℂ)*z-d).re=z.re*(z.re^2-3*z.im^2+d)-d := by
    simp [pow_succ,Complex.mul_re,Complex.mul_im]; ring
  have e := Complex.abs_re_le_norm (z^3+(d:ℂ)*z-d)
  rw [realpart] at e
  linarith only [neg_le_abs (z.re*(z.re^2-3*z.im^2+d)-d),e,le_abs_self (z.re*(z.re^2-3*z.im^2+d)),pr,gap,hmd]

private theorem cofactor_bound {d D L : ℝ} (hd : 0≤d) (hD : d≤D) {z ρ : ℂ} (hl : ‖z‖≤L) (hr : ‖ρ‖≤1) :
    ‖1+(1-z)*ρ-(1-z)*(2+(d:ℂ)+z^2)‖≤1+(1+L)*(3+D+L^2) := by
  have s : ‖1-z‖≤1+L := (norm_sub_le _ _).trans (by simpa using add_le_add_left hl 1)
  have c : ‖2+(d:ℂ)+z^2‖≤2+D+L^2 := by
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_add_le _ _).trans; simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd] using add_le_add_left hD 2
    · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hl 2
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_mul,norm_mul,norm_one]
  have bot := (norm_nonneg _).trans s
  nlinarith only [mul_le_mul s hr (norm_nonneg _) bot,mul_le_mul s c (norm_nonneg _) bot]

/-- All roots in the closed unit disk on a two-sided strip are covered,
including both unit-circle roots on the band. Constants depend only on the
positive pinning gap and the upper bulk mass bound. -/
theorem uniform_free_boundary_strip {m D : ℝ} (hm : 0<m) (hD : m≤D) :
    ∃ η : ℝ,0<η ∧ ∃ δ : ℝ,0<δ ∧ ∀ (d : ℝ),m≤d → d≤D → ∀ (z ρ : ℂ),|z.re|≤η →
      ρ≠0 → ‖ρ‖≤1 → bulkRelation d z ρ → δ≤‖1-(1-z)*ρ‖ := by
  let L := 4*(4+D)
  let P := 4*L^2+D
  let H := 1+(1+L)*(3+D+L^2)
  have dp := hm.trans_le hD
  have lp : 0<L := by dsimp [L]; positivity
  have pp : 0<P := by dsimp [P]; positivity
  have hp : 0<H := by dsimp [H]; positivity
  let η := (m/2)/P
  let δ := min (1/2:ℝ) ((m/2)/H)
  refine ⟨η,div_pos (by positivity) pp,δ,lt_min (by norm_num) (div_pos (by positivity) hp),?_⟩
  intro d md dD z ρ strip hρ hr rel
  by_cases large : L≤‖z‖
  · exact (min_le_left _ _).trans (free_edge_large_frequency (hm.le.trans md) dD hρ hr rel large)
  · have hl := le_of_lt (lt_of_not_ge large)
    have b := cubic_lower hm md dD hl strip (show η*P≤m/2 by rw [show η*P=m/2 from div_mul_cancel₀ _ pp.ne'])
    rw [free_denominator_factorization hρ rel,norm_mul] at b
    apply (min_le_right _ _).trans; apply (div_le_iff₀ hp).mpr
    exact b.trans (mul_le_mul_of_nonneg_left (cofactor_bound (hm.le.trans md) dD hl hr) (norm_nonneg _))

end
end SlabHeat3D
