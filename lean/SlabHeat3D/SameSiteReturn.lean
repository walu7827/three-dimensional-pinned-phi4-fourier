import SlabHeat3D.SameSiteReading
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "TG" => Function.HasTemperateGrowth
local notation "B" => energyDriftMatrix U
local notation "V" => slabVolume n M
local notation "X" => Fin (k+1) → J
local notation "F" => driftCost ν g
local notation "S" => symmetricTensors J (k+1)
local notation "j" => (k+1:ℕ)
local notation "P" => (1+1/ν)

/-- Return the two position legs after the site reading. Its square
sum is taken over the full pair of output coordinates. -/
theorem return_site_pair (s : LegPair k) (K : (Fin k → J) → ℂ)
    (a : Fin 2 → J) (t : Fin (k-2) → J) :
    twoLegAction U⁻¹ s K (fillLegs s a t)=
      ∑ i,(tensorEntry (chartEntry U⁻¹) a (doubleSite n M i):ℂ)*
        sameSiteRead U⁻¹ s false false K (t,i) := by
  simp_rw [inverse_tensor_symmetric hν hg he hs a]
  simp only [twoLegAction,twoLegKernel,fill_chosen,fill_rest,sameSiteRead,siteReadingRow,
    Bool.false_eq_true,if_false,tensorEntry,Fin.prod_univ_two,doubleSite,Function.Embedding.coeFn_mk,
    Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem two_leg_read_bound (s : LegPair k) (K : (Fin k → J) → ℂ) :
    cLength (twoLegAction U⁻¹ s K)≤P^2*cLength (sameSiteRead U⁻¹ s false false K) := by
  unfold cLength
  rw [←Real.sqrt_sq (show 0≤P^2 by positivity),←Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  unfold cMass
  rw [sum_fill_legs s,sum_comm,Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum; intro t _
  simp_rw [return_site_pair hν hg he hs]
  exact gram_restrict_bound _
    (tensor_array_bound _ (inverse_chart_bound (n:=n) (M:=M) hν hg he hs) 2)
    (Function.Embedding.refl _) (doubleSite n M) (fun i => sameSiteRead U⁻¹ s false false K (t,i))

end
end SlabHeat3D
