import SlabHeat3D.WaveCausalInversion
import SlabHeat3D.PhysicalPencilSynthesis
namespace SlabHeat3D
open Matrix Complex MeasureTheory
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem line_integral_neg (x t : ℝ) (f : ℝ → ℂ) : lineIntegral x t (fun y => -f y) = -lineIntegral x t f := by
  simp [lineIntegral,integral_neg]

theorem integrable_tilted_vertical {f : ℝ → ℂ} (hi : Integrable f) (x t : ℝ) :
    Integrable (fun y => Complex.exp (verticalPoint x y*t)*f y) := by
  have c : Continuous (fun y => Complex.exp (verticalPoint x y*t)) := Complex.continuous_exp.comp ((continuous_vertical_point x).mul continuous_const)
  apply (hi.norm.const_mul (Real.exp (x*t))).mono' (c.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  apply Filter.Eventually.of_forall; intro y
  simp [Complex.norm_exp,Complex.mul_re,verticalPoint]

/-- Full finite-slab time-domain inversion with its actual covariance initial
column. Holds for every positive abscissa; damping is only on the two faces. -/
theorem native_time_resolvent {n M : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) {v : Field n M} (hv : ∀ i,0≤v i)
    {u : Site n M → ℝ → Phase n M} (hu : ∀ i,IsNativeGreenPath (hartreeMatrix ν g ε v) i (u i))
    (i j : Site n M) {x t : ℝ} (hx : 0<x) (ht : 0≤t) :
    let K := complexStiffness (hartreeMatrix ν g ε v)
    let g' := fun y : ℝ => (wavePencil K faceFriction (verticalPoint x y))⁻¹ j i/verticalPoint x y
    Integrable g' ∧ (((u i t).1 j:ℂ)=K⁻¹ j i-lineIntegral x t g') := by
  intro K g'
  let q := fun s : ℝ => ((u i s).1 j:ℂ)
  have h := native_complex_wave_column hν hg hε hv (hu i)
  have init : q 0=K⁻¹ j i := by
    dsimp only [q,K]; rw [(hu i).initial,complex_stiffness_inverse _ (physical_hartree_posDef hν hg hε hv).isUnit]; rfl
  have qc : Continuous q := continuous_iff_continuousAt.mpr (fun s => (h.position s j).continuousAt)
  obtain ⟨A,hab⟩ := h.bounded j
  have spec (y : ℝ) : timeLaplace (verticalPoint x y) (fun s => q s-q 0) = -g' y := by
    let z := verticalPoint x y
    have e := (native_laplace_resolvent hν hg hε hv hu (z:=z) hx).2 i j
    rw [laplace_centered (z:=z) hx qc (fun s hs => (hab s hs).1)]
    change timeLaplace z q=(K⁻¹ j i-(wavePencil K faceFriction z)⁻¹ j i)/z at e
    change timeLaplace z q-q 0/z= -((wavePencil K faceFriction z)⁻¹ j i/z)
    rw [e,init]; ring
  have ⟨inte,inv⟩ := wave_position_line_inversion h j hx ht
  change Integrable (fun y => timeLaplace (verticalPoint x y) (fun s => q s-q 0)) at inte
  change q t=q 0+lineIntegral x t (fun y => timeLaplace (verticalPoint x y) (fun s => q s-q 0)) at inv
  rw [funext spec] at inte inv
  exact ⟨by simpa using inte.neg,by rw [line_integral_neg,init] at inv; exact inv⟩

theorem physical_cutoff_line_inversion {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν)
    (hε : 0≤ε) (hs : 3*ε<ν^4) (i j : Site n M) {x t : ℝ} (hx : 0<x) (ht : 0≤t) :
    let hg : (0:ℝ)≤1 := by norm_num
    let g := fun y => siteExactGreen hν hε hs i j (verticalPoint x y)/verticalPoint x y
    Integrable g ∧ ((cutoffPositionReading n M hν hg hε hs (n/5) t i j:ℂ)=
      siteExactGreen hν hε hs i j 0-lineIntegral x t g) := by
  intro hg g
  let v := cutoffProfile (n/5) (hartreeProfile n M hν hg hε hs) (periodicHartreeValue hν hg hε n M hs)
  let K := complexStiffness (hartreeMatrix ν 1 ε v)
  have hv (k : Site n M) : 0≤v k := cutoff_profile_nonneg (fun r => ((physical_hartree_self_consistent hν hg hε hs).1 r).1.le)
    (physical_periodic_hartree_value hν hg hε n M hs).1.le _ k
  have e := native_time_resolvent hν hg hε hv (native_green_path_solves _) i j hx ht
  have stat : K⁻¹ j i=siteExactGreen hν hε hs i j 0 := (physical_pencil_synthesis hν hε hs i j (z:=verticalPoint x 0) hx).1
  have dyn (y : ℝ) : (wavePencil K faceFriction (verticalPoint x y))⁻¹ j i/verticalPoint x y=g y := by
    rw [(physical_pencil_synthesis hν hε hs i j (z:=verticalPoint x y) hx).2]
  change Integrable (fun y : ℝ => (wavePencil K faceFriction (verticalPoint x y))⁻¹ j i/verticalPoint x y) ∧ ((cutoffPositionReading n M hν hg hε hs (n/5) t i j:ℂ)=K⁻¹ j i-lineIntegral x t _) at e
  rwa [funext dyn,stat] at e

end
end SlabHeat3D
