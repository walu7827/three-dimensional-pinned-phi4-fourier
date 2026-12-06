import SlabHeat3D.ContourRootRegularity
import Mathlib.Analysis.Fourier.Inversion
namespace SlabHeat3D
open Complex Set MeasureTheory FourierTransform
open scoped FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false

def causalTilt (x : ℝ) (f : ℝ → ℂ) := (Ioi (0:ℝ)).indicator (fun s => laplaceWeight x s*f s)
def lineIntegral (x t : ℝ) (h : ℝ → ℂ) : ℂ :=
  ((2*Real.pi:ℝ):ℂ)⁻¹ * ∫ y : ℝ,Complex.exp (verticalPoint x y*t)*h y

theorem vertical_point_parts (x y : ℝ) : verticalPoint x y=(x:ℂ)+(y:ℂ)*I := by
  apply Complex.ext <;> simp [verticalPoint]

theorem causal_fourier_eq (x : ℝ) (f : ℝ → ℂ) (v : ℝ) :
    𝓕 (causalTilt x f) v=timeLaplace (verticalPoint x (2*Real.pi*v)) f := by
  rw [Real.fourier_real_eq_integral_exp_smul,timeLaplace,←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae; apply Filter.Eventually.of_forall; intro s
  by_cases b : s∈Ioi (0:ℝ)
  · simp only [causalTilt,indicator_of_mem b,smul_eq_mul,laplaceWeight,vertical_point_parts,←mul_assoc,←Complex.exp_add]
    congr 2; push_cast; ring
  · simp [causalTilt,indicator_of_notMem b]

theorem causal_tilt_integrable {x : ℝ} (hx : 0<x) {f : ℝ → ℂ} (hc : Continuous f)
    {A : ℝ} (hA : ∀ s,0≤s → ‖f s‖≤A) : Integrable (causalTilt x f) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr (laplace_integrable_of_bounded (z:=(x:ℂ)) hx hc hA)

theorem continuous_causal_tilt {x : ℝ} {f : ℝ → ℂ} (hc : Continuous f) (h0 : f 0=0) :
    Continuous (causalTilt x f) := by
  apply continuous_indicator
  · intro s h; simp only [frontier_Ioi,mem_singleton_iff] at h; subst s; simp [h0]
  · apply Continuous.continuousOn; unfold laplaceWeight; fun_prop

/-- Angular frequency y=2πv, with the Lebesgue Jacobian and the time tilt
both retained. A causal input that vanishes initially is continuous at t=0. -/
theorem causal_line_inversion {x : ℝ} (hx : 0<x) {f : ℝ → ℂ} (hc : Continuous f)
    (zero : f 0=0) {A : ℝ} (bound : ∀ s,0≤s → ‖f s‖≤A)
    (hi : Integrable (fun y => timeLaplace (verticalPoint x y) f)) {t : ℝ} (ht : 0≤t) :
    f t=lineIntegral x t (fun y => timeLaplace (verticalPoint x y) f) := by
  let h := fun y => timeLaplace (verticalPoint x y) f
  let c := 2*Real.pi
  have cp : 0<c := by dsimp only [c]; positivity
  let g := causalTilt x f
  have gI := causal_tilt_integrable hx hc bound
  have F (v : ℝ) : 𝓕 g v=h (c*v) := causal_fourier_eq x f v
  have Ff : 𝓕 g=fun v => h (c*v) := funext F
  have fi : Integrable (𝓕 g) := Ff ▸ hi.comp_mul_left' cp.ne'
  have e := gI.fourierInv_fourier_eq fi ((continuous_causal_tilt (x:=x) hc zero).continuousAt (x:=t))
  change 𝓕⁻ (𝓕 g) t=g t at e
  have val : g t=laplaceWeight x t*f t := by
    rcases eq_or_lt_of_le ht with eq|pos
    · subst t; simp [g,causalTilt,zero]
    · exact indicator_of_mem pos _
  rw [val,Real.fourierInv_eq',Ff] at e
  let b := fun y : ℝ => Complex.exp ((y:ℂ)*I*(t:ℂ))*h y
  have point (v : ℝ) : Complex.exp (((2*Real.pi*@inner ℝ ℝ _ v t:ℝ):ℂ)*I) • h (c*v) = b (c*v) := by
    change Complex.exp (((2*Real.pi*(t*v):ℝ):ℂ)*I)*h (c*v)=b (c*v)
    dsimp only [b,c]; congr 2; push_cast; ring
  simp_rw [point] at e
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr cp)] at e
  have e2 : (c:ℂ)⁻¹*(∫ y : ℝ,b y)=laplaceWeight x t*f t := by
    have e3 := Complex.real_smul (x:=c⁻¹) (z:=∫ y : ℝ,b y)
    erw [e3,Complex.ofReal_inv] at e; exact e
  have ext (y : ℝ) : Complex.exp (verticalPoint x y*t)*h y=Complex.exp ((x:ℂ)*t)*b y := by
    dsimp only [b]; rw [vertical_point_parts,add_mul,Complex.exp_add]; ring
  change f t=(c:ℂ)⁻¹*∫ y,Complex.exp (verticalPoint x y*t)*h y
  simp_rw [ext]; erw [integral_const_mul (Complex.exp ((x:ℂ)*t)) b]
  have ee : Complex.exp ((x:ℂ)*t)*laplaceWeight x t=1 := by unfold laplaceWeight; rw [←Complex.exp_add]; simp
  calc
    f t = Complex.exp ((x:ℂ)*t)*(laplaceWeight x t*f t) := by rw [←mul_assoc,ee,one_mul]
    _ = _ := by rw [←e2]; ring

end
end SlabHeat3D
