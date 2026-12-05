import SlabHeat3D.ExcludedDriftLeg
import SlabHeat3D.SlicedDriftEstimate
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

/-- R20 (175), first line as a bound on the full sesquilinear form.
The two test tensors are independent. Dividing by j factorial gives
the ordinary coefficient pairing, with no slab-dependent loss. -/
theorem diagonal_drift_form {b : ℕ} {C : ℝ} (hb : k+1≤b) (hc : driftExponent ν g≤C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    {H K : X → ℂ} (hh : ∀ p t,H (slotPerm p t)=H t) (hk : ∀ p t,K (slotPerm p t)=K t)
    {a f : Ph → ℂ} (ha : IsGibbsGrade U γ H a) (hf : IsGibbsGrade U γ K f) :
    Integrable (fun x => conj (a x)*equilibriumAction ν g ε f x) γ ∧
    ‖(∫ x,conj (a x)*equilibriumAction ν g ε f x ∂γ)/((k+1).factorial:ℂ)-
      ∑ t,conj (H t)*diagonalDriftApprox U U⁻¹ ε K t‖≤
      ε^2*Real.exp (C*((b:ℝ)+1)^4)*(cLength H*cLength K) := by
  refine ⟨(orthogonal_generator_pair hν hg he hs ha hf).1,?_⟩
  have p : 0<((k+1).factorial:ℝ) := by positivity
  have q : ((k+1).factorial:ℂ)≠0 := by exact_mod_cast (Nat.factorial_pos (k+1)).ne'
  have e (x y z : ℂ) (hz : z≠0) : x/z-y=(x-z*y)/z := by field_simp
  rw [diagonal_drift_pair U U⁻¹ ε hh hk,e _ _ _ q]
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ p]
  exact (sliced_drift_estimate hν hg he hs hb hc small hh hk ha hf).trans_eq (by ring)

end
end SlabHeat3D
