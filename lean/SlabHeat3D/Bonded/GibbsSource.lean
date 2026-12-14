import SlabHeat3D.GibbsSource
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Slab
/-! R1, immediately before (1). The adjoint diffusion perturbation applied to the
unnormalized, interacting Gibbs density is computed pointwise. The density is
kept at the preparation temperature while changing the two bath temperatures. -/
namespace SlabHeat3D.Bonded
open scoped BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]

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

end
end SlabHeat3D.Bonded
