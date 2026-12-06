import SlabHeat3D.CausalFourierLaplace
import SlabHeat3D.BoundedLaplaceDerivatives
namespace SlabHeat3D
open Matrix Complex MeasureTheory FourierTransform
open scoped FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem continuous_vertical_laplace {x : ℝ} (hx : 0<x) {f : ℝ → ℂ} (hc : Continuous f)
    {A : ℝ} (fb : ∀ s,0≤s → ‖f s‖≤A) : Continuous (fun y => timeLaplace (verticalPoint x y) f) := by
  let g := causalTilt x f
  have gi : Integrable g := causal_tilt_integrable hx hc fb
  have F : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ gi
  have ev : (fun y => timeLaplace (verticalPoint x y) f)=fun y : ℝ => 𝓕 g (y/(2*Real.pi)) := by
    funext y; rw [causal_fourier_eq]; congr 2; field_simp
  rw [ev]; exact F.comp (continuous_id.div_const _)

theorem integrable_vertical_centered {x : ℝ} (hx : 0<x) {f p a : ℝ → ℂ}
    (f0 : f 0=0) (df : ∀ t,HasDerivAt f (p t) t) (dp : ∀ t,HasDerivAt p (a t) t)
    (ac : Continuous a) {A B C : ℝ} (fb : ∀ t,0≤t → ‖f t‖≤A) (pb : ∀ t,0≤t → ‖p t‖≤B)
    (ab : ∀ t,0≤t → ‖a t‖≤C) : Integrable (fun y => timeLaplace (verticalPoint x y) f) := by
  let D := A/x+C/x+‖p 0‖
  have fc := continuous_iff_continuousAt.mpr (fun s => (df s).continuousAt)
  apply (integrable_inv_one_add_sq.const_mul D).mono' (continuous_vertical_laplace hx fc fb).aestronglyMeasurable
  apply Filter.Eventually.of_forall; intro y
  let z := verticalPoint x y
  have a₀ := bounded_laplace_norm (z:=z) hx fb
  have a₂ := second_laplace_decay (z:=z) hx f0 df dp ac fb pb ab
  have im : |y|≤‖z‖ := Complex.abs_im_le_norm z
  have ys : y^2≤‖z‖^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) im 2
  change ‖timeLaplace z f‖≤D*(1+y^2)⁻¹
  rw [←div_eq_mul_inv]; apply (le_div_iff₀ (by positivity : 0<1+y^2)).mpr
  change ‖timeLaplace z f‖≤A/x at a₀
  change ‖z‖^2*‖timeLaplace z f‖≤C/x+‖p 0‖ at a₂
  dsimp only [D]; nlinarith only [a₀,a₂,mul_le_mul_of_nonneg_right ys (norm_nonneg (timeLaplace z f))]

/-- Every finite damped wave column supplies its own bounds. Constants used for
absolute integrability here are allowed to depend on the finite matrices. -/
theorem wave_position_line_inversion {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}
    {γ : ι → ℂ} {q p : ℝ → ι → ℂ} (h : ComplexWaveColumn K γ q p) (j : ι)
    {x t : ℝ} (hx : 0<x) (ht : 0≤t) :
    let f := fun s => q s j-q 0 j
    let H := fun y => timeLaplace (verticalPoint x y) f
    Integrable H ∧ q t j=q 0 j+lineIntegral x t H := by
  intro f H
  let a := fun s => -(K *ᵥ q s) j-γ j*p s j
  have qc (k : ι) : Continuous (fun s => q s k) := continuous_iff_continuousAt.mpr (fun t => (h.position t k).continuousAt)
  have pc (k : ι) : Continuous (fun s => p s k) := continuous_iff_continuousAt.mpr (fun t => (h.momentum t k).continuousAt)
  have ac : Continuous a := by dsimp only [a,Matrix.mulVec,dotProduct]; fun_prop
  choose c b using h.bounded
  let D := (∑ k,‖K j k‖*c k)+‖γ j‖*c j
  have ab (s : ℝ) (hs : 0≤s) : ‖a s‖≤D := by
    calc
      _ ≤ ‖(K *ᵥ q s) j‖+‖γ j*p s j‖ := by simpa [a] using norm_sub_le (-(K *ᵥ q s) j) (γ j*p s j)
      _ ≤ D := by
        apply add_le_add
        · exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (b k s hs).1 (norm_nonneg _)))
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (b j s hs).2 (norm_nonneg _)
  have fb (s : ℝ) (hs : 0≤s) : ‖f s‖≤c j+‖q 0 j‖ := (norm_sub_le _ _).trans (add_le_add (b j s hs).1 le_rfl)
  have df (s : ℝ) : HasDerivAt f (p s j) s := (h.position s j).sub_const _
  have f0 : f 0=0 := sub_self _
  have hi : Integrable H := integrable_vertical_centered hx f0 df (fun s => h.momentum s j) ac fb (fun s hs => (b j s hs).2) ab
  refine ⟨hi,?_⟩
  have e := causal_line_inversion hx ((qc j).sub continuous_const) f0 fb hi ht
  change q t j-q 0 j=lineIntegral x t H at e
  linear_combination e

end
end SlabHeat3D
