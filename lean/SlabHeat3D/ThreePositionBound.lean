import SlabHeat3D.FrontPairRead
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "TG" => Function.HasTemperateGrowth
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "Θ" => momentumReverse (n:=n) (M:=M)

variable {B : Matrix (Site n M) (Site n M) ℝ}

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "V" => slabVolume n M
local notation "P₀" => (1+1/ν)
local notation "S₀" => symmetricTensors J (k+1)
local notation "T₀" => symmetricTensors J (k+3)

/-- The polynomial factor includes the factorial ratio in the adjoint. -/
def returnCost (ν : ℝ) (k : ℕ) := ((k:ℝ)+1)*(k+2:ℝ)*(k+3:ℝ)/ν

theorem weighted_return_mass (A : Matrix I I ℝ) (K : T₀) :
    cMass (weightedReturn A K).val=slotSq (slotAdjoint A (Complex.re ∘ K.val))+
      slotSq (slotAdjoint A (Complex.im ∘ K.val)) := by
  simp only [cMass,weightedReturn,Complex.sq_norm,Complex.normSq_apply,slotSq]
  simp [pow_two,sum_add_distrib]

/-- The third position row costs at most 1/ν. The first two
rows retain the common site and every uncontracted leg. -/
theorem weighted_return_read (K : T₀) (s : LegPair (k+3)) :
    cLength (weightedReturn U⁻¹ K).val≤
      returnCost ν k*cLength (sameSiteRead U⁻¹ s false false K.val) := by
  have t (a : SlotArray J (k+3)) := slot_adjoint_pair_bound U⁻¹ (L:=1/ν^2)
    (fun z => by
      rw [show Matrix.transpose U⁻¹=U⁻¹ from (physical_energy_root_inverse hν hg he hs).2.2]
      exact physical_energy_inverse_root_bound hν hg he hs z) a
  unfold cLength
  rw [←Real.sqrt_sq (show 0≤returnCost ν k by unfold returnCost; positivity),
    ←Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [weighted_return_mass,position_pair_mass,mul_add]
  have eq : (returnCost ν k)^2=(((k:ℝ)+1)*(k+2:ℝ)*(k+3:ℝ))^2*(1/ν^2) := by
    rw [returnCost,div_pow]; ring
  rw [eq]
  exact add_le_add (t _) (t _)

end
end SlabHeat3D
