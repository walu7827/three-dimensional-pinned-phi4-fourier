import SlabHeat3D.M4DirCompare
import SlabHeat3D.M4DirIntegrate

/-!
# M4, pr:dir-energy: one interval `[r_0',r_1]`

directional.tex, proof of pr:dir-energy: "`\mathcal H'(r)+ξ_1\sum_ij_iN^S_i(r)\le Cχ(r)^2+η_*`" on
`(r_0',r_1)` (except at the kink of the weight), integrated, and "Compare the endpoints leg by leg"
give `E(r_1)\le(1-ξ)^4E(r_0')+C\int_{r_0'}^{r_1}χ^2+η_*` (`dir_interval`): `deriv_le_integrate`
for `\mathcal H=\sum_iN_i` (the dissipative term `-ξ_1\sum j_iN_i\le0` is dropped), then
`dir_energy_compare`.
-/

open Set intervalIntegral Finset

namespace SlabHeat3D.FiniteMin

/-- **One interval of the product energy.** -/
theorem dir_interval {ι : Type*} (s : Finset ι) {j : ι → ℕ} (hj : ∀ i ∈ s,4 ≤ j i) {ξ ξ1 : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) (hξ1' : 0 ≤ ξ1) {N : ι → ℝ → ℝ} {H' g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hNc : ∀ i ∈ s,ContinuousOn (N i) (Icc a b)) (hN0 : ∀ i ∈ s,∀ r ∈ Ioo a b,r ≠ c → 0 ≤ N i r) (hg : Continuous g)
    (hd : ∀ r ∈ Ioo a b,r ≠ c → HasDerivAt (fun r => ∑ i ∈ s,N i r) (H' r) r ∧
      H' r+ξ1*∑ i ∈ s,(j i:ℝ)*N i r ≤ g r)
    {z1 z0 ε : ι → ℝ} (hz0 : ∀ i ∈ s,0 ≤ z0 i)
    (h1 : ∀ i ∈ s,(1+ξ)^(j i)*z1 i-ε i ≤ N i b) (h0 : ∀ i ∈ s,N i a ≤ (1-ξ)^(j i)*z0 i+ε i) :
    ∑ i ∈ s,(1+ξ)^(j i)*z1 i ≤ (1-ξ)^4*∑ i ∈ s,(1+ξ)^(j i)*z0 i+(∫ r in a..b,g r)+2*∑ i ∈ s,ε i := by
  have hc : ContinuousOn (fun r => ∑ i ∈ s,N i r) (Icc a b) := continuousOn_finset_sum s hNc
  have hI := deriv_le_integrate (H:=fun r => ∑ i ∈ s,N i r) (H':=H') (c:=c) hab hc (fun r hr hrc => by
    obtain ⟨d1,d2⟩ := hd r hr hrc
    refine ⟨d1,?_⟩
    have : 0 ≤ ξ1*∑ i ∈ s,(j i:ℝ)*N i r :=
      mul_nonneg hξ1' (sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _) (hN0 i hi r hr hrc))
    linarith) hg
  exact dir_energy_compare s hj hξ0 hξ1 hz0 h1 h0 (by linarith)

end SlabHeat3D.FiniteMin
