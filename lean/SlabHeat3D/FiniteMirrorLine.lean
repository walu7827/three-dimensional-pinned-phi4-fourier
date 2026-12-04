import SlabHeat3D.StaticMirrorCircle
namespace SlabHeat3D
open Complex Finset MeasureTheory
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Subtract the order-J remainder from the order-zero remainder.
This uses the full inverse only on the two vertical lines. -/
theorem finite_mirror_vertical_bound {ν : ℝ} (hν : 0<ν) :
    ∃ σ : ℝ,0<σ ∧ ∀ η : ℝ,0<η → η≤σ →
    ∃ E L : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<L ∧ ∃ N : ℕ,
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
    (i j : Site n M) (J : ℕ) (z : ℂ),|z.re|=η →
    ‖siteFiniteGreen hν hε hs i j z J‖≤L/((1+‖z‖)^2) := by
  obtain ⟨σ,sp,choose⟩ := uniform_mirror_green_error_on_narrow_lines hν
  refine ⟨σ,sp,?_⟩
  intro η ep inside
  obtain ⟨E,C,L,q,Ep,sm,cp,lp,qp,q1,N,bound⟩ := choose η ep inside
  obtain ⟨N',small⟩ := geometric_long_slab qp q1 cp.le
  refine ⟨E,2*L,Ep,sm,by positivity,max N N',?_⟩
  intro n M inst hn ε hε he hs i j J z hz
  have nz : z.re≠0 := by intro h; rw [h,abs_zero] at hz; linarith
  apply face_mode_average_bound
  intro k
  let d := slabBulkMass hν hε hs n M k
  have dp : 0<d := (sq_pos_of_pos hν).trans_le (physical_background_interval hν hε he hs k).1
  obtain ⟨r0,r1,rel⟩ := contour_small_root_spec dp (Or.inl nz)
  have est := (bound n M ((le_max_left ..).trans hn) ε hε he hs k z _ (Or.inl hz) r0 r1.le rel).2 j.1 i.1
  let W := (slabModePencil hν hε hs n M k z)⁻¹ j.1 i.1
  let G := finiteMirrorGreen hν hε hs n M k z (contourSmallRoot d z) j.1 i.1 J
  let w := (1+‖z‖)^2
  have wp : 0<w := by dsimp only [w]; positivity
  have a : w*‖W‖≤L := by simpa [finiteMirrorGreen,w,W] using est 0
  have b : w*‖W-G‖≤L := (est J).trans (mul_le_of_le_one_right lp.le
    (pow_le_one₀ (by positivity) ((small n ((le_max_right ..).trans hn)).trans (by norm_num))))
  have tri : ‖G‖≤‖W‖+‖W-G‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le W (W-G)
  change ‖G‖≤2*L/w
  rw [le_div_iff₀ wp,mul_comm]
  calc
    _ ≤ w*(‖W‖+‖W-G‖) := mul_le_mul_of_nonneg_left tri wp.le
    _ ≤ 2*L := by rw [mul_add,two_mul]; exact add_le_add a b

theorem measurable_finite_mirror_line {n M : ℕ} [NeZero M] {ν ε x : ℝ} (hν : 0<ν)
    (hε : 0≤ε) (hs : 3*ε<ν^4) (i j : Site n M) (J : ℕ) (hx : x≠0) (t : ℝ) :
    Measurable (fun y => Complex.exp (verticalPoint x y*t)*
      (siteFiniteGreen hν hε hs i j (verticalPoint x y) J/verticalPoint x y)) := by
  have eq : (fun y => Complex.exp (verticalPoint x y*t)*
      (siteFiniteGreen hν hε hs i j (verticalPoint x y) J/verticalPoint x y)) =
      fun y => siteContourError hν hε hs i j 0 x t y-siteContourError hν hε hs i j J x t y := by
    funext y
    have zero : siteFiniteGreen hν hε hs i j (verticalPoint x y) 0=0 := by
      simp [siteFiniteGreen,faceModeAverage,finiteMirrorGreen]
    rw [site_contour_error_eq,site_contour_error_eq]
    rw [zero]; ring
  rw [eq]
  exact (measurable_site_contour_error hν hε hs i j 0 hx t).sub
    (measurable_site_contour_error hν hε hs i j J hx t)

/-- Absolute control, with angular frequency normalization, on either vertical
line. On the left this decays for all positive times, uniformly in the order. -/
theorem finite_mirror_line_integral {ν : ℝ} (hν : 0<ν) :
    ∃ σ : ℝ,0<σ ∧ ∀ η : ℝ,0<η → η≤σ →
    ∃ E K : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<K ∧ ∃ N : ℕ,
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
    (i j : Site n M) (J : ℕ) (x t : ℝ),|x|=η →
    let g := fun y => siteFiniteGreen hν hε hs i j (verticalPoint x y) J/verticalPoint x y
    Integrable (fun y => Complex.exp (verticalPoint x y*t)*g y) ∧
    ‖lineIntegral x t g‖≤K*Real.exp (x*t) := by
  obtain ⟨σ,sp,choose⟩ := finite_mirror_vertical_bound hν
  refine ⟨σ,sp,?_⟩
  intro η ep inside
  obtain ⟨E,L,Ep,sm,lp,N,bound⟩ := choose η ep inside
  refine ⟨E,L/(2*η),Ep,sm,by positivity,N,?_⟩
  intro n M inst hn ε hε he hs i j J x t hx g
  let f := fun y => Complex.exp (verticalPoint x y*t)*g y
  let A := Real.exp (x*t)*L/η
  have xn : x≠0 := by intro h; rw [h,abs_zero] at hx; linarith
  have m : Measurable f := measurable_finite_mirror_line hν hε hs i j J xn t
  have b (y : ℝ) : ‖f y‖≤A*(1+y^2)⁻¹ := by
    let z := verticalPoint x y
    have xl : η≤‖z‖ := hx ▸ (Complex.abs_re_le_norm z)
    have im : |y|≤‖z‖ := Complex.abs_im_le_norm z
    have yb : 1+y^2≤(1+‖z‖)^2 := by
      nlinarith only [sq_abs y,mul_le_mul im im (abs_nonneg _) (norm_nonneg z),norm_nonneg z]
    have v := (bound n M hn ε hε he hs i j J z hx).trans
      (div_le_div_of_nonneg_left lp.le (by positivity : 0<1+y^2) yb)
    have tilt : ‖Complex.exp (z*t)‖=Real.exp (x*t) := by simp [Complex.norm_exp,verticalPoint,z]
    change ‖Complex.exp (z*t)*(siteFiniteGreen hν hε hs i j z J/z)‖≤_
    rw [norm_mul,tilt,norm_div]
    calc
      _ ≤ Real.exp (x*t)*(L/(1+y^2)/η) := mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right v (norm_nonneg z)).trans (div_le_div_of_nonneg_left (by positivity) ep xl)) (Real.exp_pos _).le
      _ = _ := by dsimp only [A]; ring
  have maj := integrable_inv_one_add_sq.const_mul A
  have ae : ∀ᵐ y : ℝ ∂volume, ‖f y‖≤A*(1+y^2)⁻¹ := Filter.Eventually.of_forall b
  have fi : Integrable f := maj.mono' m.aestronglyMeasurable ae
  have val : ‖∫ y,f y‖≤A*Real.pi := by
    apply (norm_integral_le_integral_norm _).trans
    simpa only [integral_const_mul,integral_univ_inv_one_add_sq] using integral_mono_ae fi.norm maj ae
  refine ⟨fi,?_⟩
  change ‖((2*Real.pi:ℝ):ℂ)⁻¹*(∫ y,f y)‖≤_
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*Real.pi)]
  exact (mul_le_mul_of_nonneg_left val (by positivity : 0≤(2*Real.pi)⁻¹)).trans_eq
    (by dsimp only [A]; field_simp)

end
end SlabHeat3D
