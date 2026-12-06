import SlabHeat3D.SignedSlitIntegral
namespace SlabHeat3D
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The exponent is bounded across each fixed strip at fixed time.
The regularized numerator includes the static subtraction even at high frequency. -/
theorem high_inversion_slope {G : ℂ → ℂ} (hg : Tendsto G highImaginary (𝓝 0))
    (η : ℝ) {t : ℝ} (ht : 0≤t) (δ : ℝ) (dp : 0<δ) :
    ∃ Y : ℝ,∀ y,Y≤|y| → ∀ u : ℝ,|u|≤η →
    ‖dslope (fun z => -Complex.exp (z*t)*G z) 0 (verticalPoint u y)‖≤δ := by
  have small := Metric.tendsto_nhds.mp hg 1 zero_lt_one
  obtain ⟨Y,b⟩ := eventually_atTop.mp (eventually_comap.mp small)
  let A := Real.exp (η*t)+‖G 0‖
  refine ⟨max Y (max 1 (A/δ)),?_⟩
  intro y hy u hu
  let z := verticalPoint u y
  have h := b |y| ((le_max_left ..).trans hy) z rfl
  rw [dist_zero_right] at h
  have v : max 1 (A/δ)≤‖z‖ :=
    ((le_max_right ..).trans hy).trans (Complex.abs_im_le_norm z)
  have zp : 0<‖z‖ := zero_lt_one.trans_le ((le_max_left ..).trans v)
  have tilt : ‖-Complex.exp (z*t)‖≤Real.exp (η*t) := by
    rw [norm_neg,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((le_abs_self u).trans hu) ht)
  rw [regular_slope_eq _ (norm_pos_iff.mp zp),norm_div,div_le_iff₀ zp]
  apply (norm_sub_le _ _).trans
  simp only [zero_mul,Complex.exp_zero,neg_one_mul,norm_neg]
  have bnd : A≤δ*‖z‖ := by
    rw [mul_comm]; exact (div_le_iff₀ dp).mp ((le_max_right ..).trans v)
  apply le_trans _ bnd
  apply add_le_add _ le_rfl
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) h.le).trans (by simpa using tilt)

def signedBankDensity (R L : ℝ → ℂ) (t y : ℝ) :=
  -Complex.exp (verticalPoint 0 y*t)*(R y-L y)/verticalPoint 0 y

/-- The full static addend and the two upward vertical integrals reduce
to one ordinary integral of the boundary jump, including its sign. -/
theorem inversion_by_banks {η t : ℝ} (hp : 0<η) (ht : 0≤t) (G : ℂ → ℂ) (R L : ℝ → ℂ)
    (d0 : DifferentiableAt ℂ G 0)
    (hol : ∀ z : ℂ,|z.re|≤η → z.re≠0 → DifferentiableAt ℂ G z)
    (right : ∀ y,Tendsto G (𝓝[openBank η] (verticalPoint 0 y)) (𝓝 (R y)))
    (left : ∀ y,Tendsto G (𝓝[openBank (-η)] (verticalPoint 0 y)) (𝓝 (L y)))
    (agree : ∃ Y : ℝ,∀ y,Y≤|y| → R y=G (verticalPoint 0 y) ∧ L y=G (verticalPoint 0 y))
    (high : Tendsto G highImaginary (𝓝 0))
    (inte : ∀ x : ℝ,|x|=η →
      Integrable (fun y => Complex.exp (verticalPoint x y*t)*(G (verticalPoint x y)/verticalPoint x y))) :
    let g := fun x y => G (verticalPoint x y)/verticalPoint x y
    Continuous (signedBankDensity R L t) ∧ Integrable (signedBankDensity R L t) ∧
    ((2*Real.pi:ℝ):ℂ)⁻¹*(∫ y : ℝ,signedBankDensity R L t y)=
      G 0+lineIntegral (-η) t (g (-η))-lineIntegral η t (g η) := by
  intro g
  let w := fun z : ℂ => -Complex.exp (z*t)
  let F := fun z => w z*G z
  let b := fun (B : ℝ → ℂ) (y : ℝ) => w (verticalPoint 0 y)*B y
  have wd (z : ℂ) : DifferentiableAt ℂ w z := ((differentiableAt_id.mul_const _).cexp).neg
  have wb (x y : ℝ) : Tendsto w (𝓝[openBank x] (verticalPoint 0 y)) (𝓝 (w (verticalPoint 0 y))) :=
    (wd _).continuousAt.continuousWithinAt
  have tail : ∀ δ : ℝ,0<δ → ∃ Y : ℝ,∀ y,Y≤|y| →
      b R y=F (verticalPoint 0 y) ∧ b L y=F (verticalPoint 0 y) ∧
      ∀ u : ℝ,|u|≤η → ‖dslope F 0 (verticalPoint u y)‖≤δ := by
    intro δ dp
    obtain ⟨Y,a⟩ := agree
    obtain ⟨T,h⟩ := high_inversion_slope high η ht δ dp
    refine ⟨max Y T,?_⟩
    intro y hy
    obtain ⟨r,l⟩ := a y ((le_max_left ..).trans hy)
    exact ⟨congrArg (w (verticalPoint 0 y)*·) r,congrArg (w (verticalPoint 0 y)*·) l,
      h y ((le_max_right ..).trans hy)⟩
  have neg (x y : ℝ) : F (verticalPoint x y)/verticalPoint x y=
      -(Complex.exp (verticalPoint x y*t)*g x y) := by dsimp only [F,w,g]; ring
  have fi (x : ℝ) (hx : |x|=η) : Integrable (fun y => F (verticalPoint x y)/verticalPoint x y) := by
    simp_rw [neg]; exact (inte x hx).neg
  have e := signed_slit_integral hp F (b R) (b L) ((wd _).mul d0)
    (fun z hz nz => (wd _).mul (hol z hz nz))
    (fun y => (wb η y).mul (right y)) (fun y => (wb (-η) y).mul (left y)) tail fi
  dsimp only at e
  have same : (fun y => (b R y-b L y)/verticalPoint 0 y)=signedBankDensity R L t := by
    funext y; simp only [b,w,signedBankDensity,mul_sub]
  rw [same] at e
  obtain ⟨c,i,eq⟩ := e
  refine ⟨c,i,?_⟩
  simp_rw [neg,integral_neg,show F 0= -G 0 by simp [F,w] ] at eq
  unfold lineIntegral
  have nz : ((2*Real.pi:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have alg (a b j u p : ℂ) (np : p≠0) (e : -a- -b=j+ -u*p) :
      p⁻¹*j=u+p⁻¹*b-p⁻¹*a := by
    rw [eq_sub_of_add_eq e.symm]
    field_simp
    ring
  exact alg _ _ _ _ _ nz eq

end
end SlabHeat3D
