import SlabHeat3D.ThreePositionBound
import SlabHeat3D.ReversedPositionRead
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
local notation "L" => equilibriumAction ν g ε
variable {B : Matrix (Site n M) (Site n M) ℝ}

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "V" => slabVolume n M
local notation "P₀" => (1+1/ν)
local notation "S₀" => symmetricTensors J (k+1)
local notation "T₀" => symmetricTensors J (k+3)

theorem return_cost_nonneg (k : ℕ) (h : 0<ν) : 0≤returnCost ν k := by
  unfold returnCost; positivity

theorem positive_pair_exists (k : ℕ) : Nonempty (LegPair (k+3)) := by
  have h : ((univ : Finset (Fin (k+3))).powersetCard 2).Nonempty := by
    rw [powersetCard_nonempty,card_univ,Fintype.card_fin]; omega
  exact ⟨⟨h.choose,h.choose_spec⟩⟩

def leadingReturn (A : Matrix I I ℝ) (K : T₀) :=
  reverseTensor (weightedReturn A (reverseTensor K))

theorem leading_return_read (K : T₀) :
    cLength (leadingReturn U⁻¹ K).val/Real.sqrt V≤returnCost ν k*pairAtZero U⁻¹ K.val := by
  obtain ⟨s⟩ := positive_pair_exists k
  rw [leadingReturn,reverse_length]
  have h := weighted_return_read hν hg he hs (reverseTensor K) s
  rw [reverse_position_read] at h
  refine (div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (same_site_le _ _ _ _ _) (return_cost_nonneg k hν)

theorem return_operator (K : T₀) :
    cLength (reverseTensor (weightedReturn U⁻¹ K)).val≤
      (returnCost ν k*P₀^2)*cLength K.val := by
  obtain ⟨s⟩ := positive_pair_exists k
  rw [reverse_length,mul_assoc]
  exact (weighted_return_read hν hg he hs K s).trans
    (mul_le_mul_of_nonneg_left (position_read_bound hν hg he hs s K.val) (return_cost_nonneg k hν))

end
end SlabHeat3D
