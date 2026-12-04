import SlabHeat3D.BulkRootBounds
namespace SlabHeat3D
open Complex
noncomputable section

private theorem near_circle_symbol {ρ : ℂ} (lo : 1/2≤‖ρ‖) (hi : ‖ρ‖≤1) :
    (ρ+ρ⁻¹).re≤2+2*(1-‖ρ‖) ∧ |(ρ+ρ⁻¹).im|≤4*(1-‖ρ‖) := by
  let r := ‖ρ‖
  have rp : 0<r := by dsimp [r]; linarith only [lo]
  have r2 : 0<r^2 := sq_pos_of_pos rp
  have sq1 : r^2≤1 := by nlinarith only [mul_le_mul_of_nonneg_right hi rp.le]
  have x := Complex.re_le_norm ρ
  constructor
  · rw [Complex.add_re,Complex.inv_re,Complex.normSq_eq_norm_sq]
    change ρ.re+ρ.re/r^2≤2+2*(1-r)
    apply (add_le_add x (div_le_div_of_nonneg_right x r2.le)).trans
    have simpR : r/r^2=1/r := by field_simp
    rw [simpR]; apply le_of_mul_le_mul_right (a:=r) _ rp
    rw [add_mul,one_div_mul_cancel rp.ne']
    have t : (1-r)^2≤2*r*(1-r) := by
      have : 1-r≤2*r := by change 1/2≤r at lo; linarith
      nlinarith only [mul_le_mul_of_nonneg_right this (sub_nonneg.mpr hi)]
    nlinarith only [t]
  · rw [Complex.add_im,Complex.inv_im,Complex.normSq_eq_norm_sq]
    change |ρ.im+ -ρ.im/r^2|≤4*(1-r)
    have f : ρ.im+ -ρ.im/r^2= -ρ.im*(1/r^2-1) := by ring
    have non : 0≤1/r^2-1 := sub_nonneg.mpr ((one_le_div r2).mpr sq1)
    rw [f,abs_mul,abs_neg,abs_of_nonneg non]
    apply (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm ρ) non).trans
    have e : r*(1/r^2-1)=1/r-r := by field_simp
    rw [e]; apply le_of_mul_le_mul_right (a:=r) _ rp
    rw [sub_mul,one_div_mul_cancel rp.ne']
    have bound : 1+r≤4*r := by change 1/2≤r at lo; linarith
    nlinarith only [mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr hi)]

/-- A single radial gap on both vertical lines and at zero frequency. -/
theorem uniform_vertical_root_gap {m η : ℝ} (hm : 0<m) (he : 0<η) :
    ∃ q : ℝ,0<q ∧ q<1 ∧ ∀ (d : ℝ),m≤d → ∀ (z ρ : ℂ),(η≤|z.re| ∨ z=0) →
        ‖ρ‖≤1 → bulkRelation d z ρ → ‖ρ‖≤q := by
  let t := min 1 (m/4)
  let s := min (1/2:ℝ) (min (m/4) (η*t/2))
  have tp : 0<t := lt_min (by norm_num) (by positivity)
  have sp : 0<s := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have sl : s≤1/2 := min_le_left _ _
  refine ⟨1-s,by linarith only [sl],by linarith only [sp],?_⟩
  intro d hd z ρ line hr rel
  by_cases small : ‖ρ‖≤1/2
  · linarith only [small,sl]
  obtain ⟨re,im⟩ := near_circle_symbol (le_of_not_ge small) hr
  change ρ+ρ⁻¹=2+(d:ℂ)+z^2 at rel
  rw [rel] at re im
  simp [pow_two,Complex.mul_re,Complex.mul_im] at re im
  by_cases low : |z.im|≤t
  · have b1 : |z.im|≤1 := low.trans (min_le_left _ _)
    have b2 : |z.im|≤m/4 := low.trans (min_le_right _ _)
    have b := mul_le_mul_of_nonneg_right b1 (abs_nonneg z.im)
    rw [←sq,one_mul,sq_abs] at b
    have sm : s≤m/4 := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith only [re,sm,b,b2,hd,sq_nonneg z.re,hm.le]
  · have hY : t≤|z.im| := le_of_lt (lt_of_not_ge low)
    have hX : η≤|z.re| := line.resolve_right (by intro h; subst z; simp at low; linarith)
    have b : 2*(η*t)≤|z.re*z.im+z.im*z.re| := by
      rw [show z.re*z.im+z.im*z.re=2*(z.re*z.im) by ring,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hX hY tp.le (abs_nonneg _)) (by norm_num)
    have sm : s≤η*t/2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [b,im,sm,mul_comm z.re z.im]

end
end SlabHeat3D
