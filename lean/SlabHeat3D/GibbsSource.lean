import SlabHeat3D.Slab
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! R1, immediately before (1). The adjoint diffusion perturbation applied to the
unnormalized, interacting Gibbs density is computed pointwise. The density is
kept at the preparation temperature while changing the two bath temperatures. -/
namespace SlabHeat3D
open scoped BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

def weight (ν g ε : ℝ) (q p : Field n M) : ℝ :=
  Real.exp (-hamiltonian ν g ε q p)

private theorem gaussianSlice (c x : ℝ) :
    deriv (deriv (fun u : ℝ => Real.exp (-(u^2/2 + c)))) x =
    (x^2-1) * Real.exp (-(x^2/2+c)) := by
  have h (u : ℝ) : HasDerivAt (fun v : ℝ => Real.exp (-(v^2/2 + c)))
      (-u * Real.exp (-(u^2/2+c))) u := by
    convert (((((hasDerivAt_id u).pow 2).div_const 2).add_const c).neg.exp) using 1
    simp
    ring
  rw [show deriv (fun u : ℝ => Real.exp (-(u^2/2+c))) =
    (fun u => -u * Real.exp (-(u^2/2+c))) from funext (fun u => (h u).deriv)]
  convert (((hasDerivAt_id x).neg.mul (h x)).deriv) using 1
  simp
  ring

def momentumHessianDiag (f : Field n M → ℝ) (p : Field n M) (s : Site n M) : ℝ :=
  deriv (deriv (fun u => f (Function.update p s u))) (p s)

theorem hamiltonian_update (ν g ε : ℝ) (q p : Field n M) (s : Site n M) (u : ℝ) :
    hamiltonian ν g ε q (Function.update p s u) =
      u^2 / 2 + ((∑ i ∈ Finset.univ.erase s, p i ^ 2 / 2) + potential ν g ε q) := by
  classical
  unfold hamiltonian
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
  simp only [Function.update_self]
  have he : (∑ i ∈ Finset.univ.erase s, Function.update p s u i ^ 2 / 2) =
      ∑ i ∈ Finset.univ.erase s, p i ^ 2 / 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [he]
  ring

theorem weight_hessian (ν g ε : ℝ) (q p : Field n M) (s : Site n M) :
    momentumHessianDiag (weight ν g ε q) p s = (p s ^ 2 - 1) * weight ν g ε q p := by
  classical
  let c := (∑ i ∈ Finset.univ.erase s, p i ^ 2 / 2) + potential ν g ε q
  have split (u : ℝ) : hamiltonian ν g ε q (Function.update p s u) = u^2/2 + c :=
    hamiltonian_update ν g ε q p s u
  have e : (fun u => weight ν g ε q (Function.update p s u)) =
      fun u : ℝ => Real.exp (-(u^2/2 + c)) := by
    funext u
    rw [weight, split]
  unfold momentumHessianDiag
  rw [e, gaussianSlice]
  have h0 := congrFun e (p s)
  simp only [Function.update_eq_self] at h0
  rw [h0]

def signedBathHessian (f : Field n M → ℝ) (p : Field n M) : ℝ :=
  ((∑ a : Face M, momentumHessianDiag f p (left a)) -
    ∑ a : Face M, momentumHessianDiag f p (right a)) / 2

theorem signedBathHessian_weight (ν g ε : ℝ) (q p : Field n M) :
    signedBathHessian (weight ν g ε q) p = sigma p * weight ν g ε q p := by
  simp only [signedBathHessian, weight_hessian, sigma, ← Finset.sum_mul]
  ring

end
end SlabHeat3D
