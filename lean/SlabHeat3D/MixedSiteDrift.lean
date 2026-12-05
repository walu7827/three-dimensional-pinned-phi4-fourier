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

local notation "Y" => Fin (j-2) → J

private theorem weighted_sign (i : I) (c : ℂ) (z : J → ℂ) :
    (∑ x,(siteReadingRow U⁻¹ false i x:ℂ)*c*(∑ r,(B r x:ℂ)*z r))=
      -(∑ x,(siteReadingRow U⁻¹ true i x:ℂ)*c*z x) := by
  have e (a b : ℂ) : a*c*b=c*(a*b) := by ring
  simp_rw [e,←mul_sum]
  rw [position_reads_transposed_leg hν hg he hs,mul_neg]

theorem read_first_drift (s : LegPair j) (K : X → ℂ) :
    sameSiteRead U⁻¹ s false false (driftLeg U (readLeg s 0) K)=
      -sameSiteRead U⁻¹ s true false K := by
  funext ⟨t,i⟩
  rw [Pi.neg_apply,read_two_coordinates,read_two_coordinates,sum_comm,
    sum_comm (f:=fun x y => (siteReadingRow U⁻¹ true i x:ℂ)*
      (siteReadingRow U⁻¹ false i y:ℂ)*K (fillLegs s ![x,y] t)),←sum_neg_distrib]
  apply sum_congr rfl; intro y _
  have e (x : J) : driftLeg U (readLeg s 0) K (fillLegs s ![x,y] t)=
      ∑ r,(B r x:ℂ)*K (fillLegs s ![r,y] t) := by
    rw [driftLeg,show fillLegs s ![x,y] t (readLeg s 0)=x from fill_chosen s _ t 0]
    simp_rw [fill_update,update_first_coordinate]
  simp_rw [e]
  exact weighted_sign hν hg he hs i _ (fun r => K (fillLegs s ![r,y] t))

theorem read_second_drift (s : LegPair j) (K : X → ℂ) :
    sameSiteRead U⁻¹ s false false (driftLeg U (readLeg s 1) K)=
      -sameSiteRead U⁻¹ s false true K := by
  funext ⟨t,i⟩
  rw [Pi.neg_apply,read_two_coordinates,read_two_coordinates,←sum_neg_distrib]
  apply sum_congr rfl; intro x _
  have e (y : J) : driftLeg U (readLeg s 1) K (fillLegs s ![x,y] t)=
      ∑ r,(B r y:ℂ)*K (fillLegs s ![x,r] t) := by
    rw [driftLeg,show fillLegs s ![x,y] t (readLeg s 1)=y from fill_chosen s _ t 1]
    simp_rw [fill_update,update_second_coordinate]
  simp_rw [e,mul_comm (siteReadingRow U⁻¹ false i x:ℂ)]
  exact weighted_sign hν hg he hs i _ (fun r => K (fillLegs s ![x,r] t))

/-- The plus sign in the second line of (175) yields two negative
mixed site readings because the rows see C a_i. -/
theorem selected_site_identity (s : LegPair j) (K : X → ℂ) :
    sameSiteRead U⁻¹ s false false (fun a => ∑ h ∈ s.val,driftLeg U h K a)=
      -sameSiteRead U⁻¹ s true false K-sameSiteRead U⁻¹ s false true K := by
  rw [←read_first_drift hν hg he hs,sub_eq_add_neg,←read_second_drift hν hg he hs]
  funext z
  simp only [sameSiteRead,sum_read_legs,Pi.add_apply,mul_add,sum_add_distrib]

end
end SlabHeat3D
