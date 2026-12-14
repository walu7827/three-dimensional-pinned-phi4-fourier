import SlabHeat3D.Energy
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.Preparation
import SlabHeat3D.Bonded.Slab
/-! Microscopic energy localization for R1, before passage to a process or a time limit. -/
namespace SlabHeat3D.Bonded
open scoped ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]

def energy (ν g ε : ℝ) (x : Phase n M) : ℝ := hamiltonian ν g ε x.1 x.2

theorem smooth_energy (ν g ε : ℝ) : ContDiff ℝ ∞ (energy (n:=n) (M:=M) ν g ε) := by
  unfold energy hamiltonian potential
  fun_prop

theorem momentumD_energy (ν g ε : ℝ) (s : Site n M) (x : Phase n M) :
    momentumD s (energy ν g ε) x = x.2 s := by
  have h := deriv_momentum_slice (smooth_energy ν g ε) x.1 x.2 s (x.2 s)
  simp only [Function.update_eq_self, Prod.mk.eta] at h
  rw [← h]
  simp only [energy, hamiltonian_update]
  convert (((((hasDerivAt_id (x.2 s)).pow 2).div_const 2).add_const _).deriv) using 1
  simp

private theorem momentumD_self (s : Site n M) (x : Phase n M) :
    momentumD s (fun y => y.2 s) x = 1 := by
  have h := deriv_momentum_slice (f:=fun y : Phase n M => y.2 s) (by fun_prop)
    x.1 x.2 s (x.2 s)
  simpa using h.symm

end
end SlabHeat3D.Bonded
