import SlabHeat3D.SelectedDrift
import SlabHeat3D.CoefficientLength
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

theorem drift_leg_length (h : Fin j) {K : X → ℂ} (hk : ∀ p t,K (slotPerm p t)=K t) :
    cLength (driftLeg U h K)≤F*cLength K := by
  have fp := zero_le_one.trans (drift_cost_one (ν:=ν) hg)
  apply coeff_of_square fp
  unfold cMass
  rw [←Equiv.sum_comp (Fin.insertNthEquiv (fun _ => J) h),Fintype.sum_prod_type,
    slot_sum_tail (fun t => ‖K t‖^2),sum_comm,mul_sum]
  apply sum_le_sum; intro t _
  change (∑ i,‖driftLeg U h K (insertLeg h i t)‖^2)≤_
  simp_rw [drift_insert U h hk]
  have e := transpose_coeff_bound fp (energy_drift_bound hν hg he hs)
    (fun r => headSlices K r t)
  have q := pow_le_pow_left₀ (coeff_nonneg _) e 2
  rw [mul_pow,c_length_sq,c_length_sq] at q
  exact q

theorem harmonic_action_length {K : X → ℂ} (hk : ∀ p t,K (slotPerm p t)=K t) :
    cLength (harmonicAction U K)≤((j:ℝ)*F)*cLength K := by
  have t := coeff_sum univ (fun h => driftLeg U h K) (F*cLength K)
    (fun h _ => drift_leg_length hν hg he hs h hk)
  rw [card_univ,Fintype.card_fin,←mul_assoc] at t
  exact t

/-- Count the chosen pair only once. Each pair carries two transpose
actions and the row restriction bound from (174). -/
theorem selected_drift_length {K : X → ℂ} (hk : ∀ p t,K (slotPerm p t)=K t) :
    cLength (selectedDrift U U⁻¹ K)≤(2*(j:ℝ)^2*P^4*F)*cLength K := by
  have fp := zero_le_one.trans (drift_cost_one (ν:=ν) hg)
  have kn := coeff_nonneg K
  have e (s : LegPair j) :
      cLength (twoLegAction U⁻¹ s (fun t => ∑ h ∈ s.val,driftLeg U h K t))≤
        P^4*(2*(F*cLength K)) := by
    have a := coeff_sum s.val (fun h => driftLeg U h K) (F*cLength K)
      (fun h _ => drift_leg_length hν hg he hs h hk)
    rw [leg_pair_card,Nat.cast_ofNat] at a
    exact (coeff_of_square (by positivity : 0≤P^4) (two_leg_bound hν hg he hs s _)).trans
      (mul_le_mul_of_nonneg_left a (by positivity))
  have t := coeff_sum univ _ _ (fun s _ => e s)
  rw [card_univ] at t
  exact (t.trans (mul_le_mul_of_nonneg_right (pair_count j) (by positivity))).trans_eq (by ring)

end
end SlabHeat3D
