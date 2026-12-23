import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# M4: the endpoint comparison of pr:dir-energy

directional.tex, proof of Proposition pr:dir-energy:
> Compare the endpoints leg by leg. [...] `⟨PS_h(0)⟩_Z≥(1+ξ_0/2)⟨P⟩_Z-η_*` [...] Similarly at `T_0`.
> Iterating `j` times costs `C^jη_*`. Hence, for a fixed small `c_2` and
> `E(r)=∑_ie^{c_2j_i}‖Z_i(r)‖²`, `E(r_1)≤1_{r_1≥T_0}qE(r_1-T_0)+C∫χ²+η_*`, `q=(1-ξ_0/2)^4<1`
> [...]; four is the least number of legs.

Here the leg-by-leg comparison is taken as its result on each level (`N_i(r_1)≥(1+ξ)^{j_i}‖Z_i(r_1)‖²-ε_i`,
`N_i(r_0')≤(1-ξ)^{j_i}‖Z_i(r_0')‖²+ε_i`, `ξ=ξ_0/2`), the integrated `𝓗'` inequality as
`∑N_i(r_1)≤∑N_i(r_0')+A`, and `c_2=log(1+ξ)`, so `e^{c_2j}=(1+ξ)^j` exactly.
-/

namespace SlabHeat3D.FiniteMin
open Finset

/-- **Endpoint comparison.** With `j_i≥4`, `0≤ξ<1`:
`∑(1+ξ)^{j_i}‖Z_i(r_1)‖²≤(1-ξ)^4∑(1+ξ)^{j_i}‖Z_i(r_0')‖²+A+2∑ε_i`. -/
theorem dir_energy_compare {ι : Type*} (s : Finset ι) {j : ι → ℕ} (hj : ∀ i ∈ s,4 ≤ j i) {ξ A : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) {N1 N0 z1 z0 ε : ι → ℝ} (hz0 : ∀ i ∈ s,0 ≤ z0 i)
    (h1 : ∀ i ∈ s,(1+ξ)^(j i)*z1 i-ε i ≤ N1 i) (h0 : ∀ i ∈ s,N0 i ≤ (1-ξ)^(j i)*z0 i+ε i)
    (hH : ∑ i ∈ s,N1 i ≤ ∑ i ∈ s,N0 i+A) :
    ∑ i ∈ s,(1+ξ)^(j i)*z1 i ≤ (1-ξ)^4*∑ i ∈ s,(1+ξ)^(j i)*z0 i+A+2*∑ i ∈ s,ε i := by
  have hle : ∀ i ∈ s,(1-ξ)^(j i)*z0 i ≤ (1-ξ)^4*((1+ξ)^(j i)*z0 i) := by
    intro i hi
    have hb : (1-ξ)^(j i)=(1-ξ)^4*(1-ξ)^(j i-4) := by rw [← pow_add]; congr 1; have := hj i hi; omega
    have hc : (1-ξ)^(j i-4) ≤ (1+ξ)^(j i) :=
      calc (1-ξ)^(j i-4) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        _ ≤ (1+ξ)^(j i) := one_le_pow₀ (by linarith)
    rw [hb,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (hz0 i hi)) (pow_nonneg (by linarith) _)
  have a1 : ∑ i ∈ s,(1+ξ)^(j i)*z1 i ≤ ∑ i ∈ s,N1 i+∑ i ∈ s,ε i := by
    rw [← sum_add_distrib]; exact sum_le_sum fun i hi => by linarith [h1 i hi]
  have a0 : ∑ i ∈ s,N0 i ≤ (1-ξ)^4*∑ i ∈ s,(1+ξ)^(j i)*z0 i+∑ i ∈ s,ε i := by
    rw [mul_sum,← sum_add_distrib]; exact sum_le_sum fun i hi => by linarith [h0 i hi,hle i hi]
  linarith

/-- `e^{c_2j}=(1+ξ)^j` for `c_2=log(1+ξ)`. -/
theorem exp_log_pow {ξ : ℝ} (hξ : 0 ≤ ξ) (j : ℕ) : Real.exp (Real.log (1+ξ)*j)=(1+ξ)^j := by
  rw [mul_comm,Real.exp_nat_mul,Real.exp_log (by linarith)]

end SlabHeat3D.FiniteMin
