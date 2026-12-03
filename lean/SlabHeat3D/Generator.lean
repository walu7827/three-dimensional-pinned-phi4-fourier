import SlabHeat3D.WeakSource

/-! The backward differential expression of the original finite process.
Only the two boundary diffusion coefficients vary with the bias. -/
namespace SlabHeat3D
open MeasureTheory
open scoped ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M]

def positionD (s : Site n M) (f : Phase n M → ℝ) (x : Phase n M) : ℝ :=
  fderiv ℝ f x (Pi.single s 1, 0)

def hamiltonDrift (ν g ε : ℝ) (f : Phase n M → ℝ) (x : Phase n M) : ℝ :=
  ∑ s, (x.2 s * positionD s f x -
    positionD s (fun y => hamiltonian ν g ε y.1 y.2) x * momentumD s f x)

def reservoir (T : ℝ) (s : Site n M) (f : Phase n M → ℝ) (x : Phase n M) : ℝ :=
  T * momentumD s (momentumD s f) x - x.2 s * momentumD s f x

def generator (ν g ε d : ℝ) (f : Phase n M → ℝ) (x : Phase n M) : ℝ :=
  hamiltonDrift ν g ε f x + (∑ a : Face M, reservoir (1+d/2) (left a) f x) +
    ∑ a : Face M, reservoir (1-d/2) (right a) f x

theorem generator_bias (ν g ε d : ℝ) (f : Phase n M → ℝ) (x : Phase n M) :
    generator ν g ε d f x = generator ν g ε 0 f x + d * bathPerturbation f x := by
  simp only [generator, reservoir, bathPerturbation, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, zero_div, add_zero, sub_zero, one_mul]
  ring

theorem generator_bias_hasDerivAt (ν g ε d : ℝ) (f : Phase n M → ℝ) (x : Phase n M) :
    HasDerivAt (fun b => generator ν g ε b f x) (bathPerturbation f x) d := by
  rw [show (fun b => generator ν g ε b f x) = (fun b => generator ν g ε 0 f x + b * bathPerturbation f x) from funext (fun b => generator_bias ν g ε b f x)]
  convert ((hasDerivAt_id d).mul_const (bathPerturbation f x)).const_add
    (generator ν g ε 0 f x) using 1
  simp

/-- Weak source at fixed preparation, before propagation by the stochastic semigroup. -/
theorem gibbs_generator_bias_derivative {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
    {f : Phase n M → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, deriv (fun b => generator ν g ε b f x) 0 ∂gibbs n M ν g ε) =
      ∫ x, sigma x.2 * f x ∂gibbs n M ν g ε := by
  simp_rw [(generator_bias_hasDerivAt ν g ε 0 f _).deriv]
  exact gibbs_bathPerturbation hν hg hε hf hc

end
end SlabHeat3D
