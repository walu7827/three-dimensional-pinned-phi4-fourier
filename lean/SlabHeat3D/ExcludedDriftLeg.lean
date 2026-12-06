import SlabHeat3D.LiftTailPair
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

/-- The two explicit operators on the first line of R20 (175).
The two selected labels exclude h, even if the coordinates coincide. -/
def diagonalDriftApprox (W A : Matrix I I ℝ) (ε : ℝ) (K : X → ℂ) (a : X) :=
  (∑ h,driftLeg W h K a)-
    3*(ε:ℂ)*∑ s : LegPair (k+1),twoLegAction A s
      (fun t => ∑ h : Fin (k+1) with h ∉ s.val,driftLeg W h K t) a

def markedDrift (W A : Matrix I I ℝ) (ε : ℝ) (h : Fin (k+1)) (K : X → ℂ) (a : X) :=
  driftLeg W h K a-3*(ε:ℂ)*∑ s : LegPair (k+1) with h ∉ s.val,
    twoLegAction A s (driftLeg W h K) a

theorem diagonal_as_marked (W A : Matrix I I ℝ) (ε : ℝ) (K : X → ℂ) (a : X) :
    diagonalDriftApprox W A ε K a=∑ h,markedDrift W A ε h K a := by
  have e (s : LegPair (k+1)) :
      twoLegAction A s (fun t => ∑ h : Fin (k+1) with h ∉ s.val,driftLeg W h K t) a=
      ∑ h : Fin (k+1) with h ∉ s.val,twoLegAction A s (driftLeg W h K) a := by
    unfold twoLegAction
    simp only [mul_sum]
    rw [sum_comm]
  simp only [diagonalDriftApprox,markedDrift,e,sum_sub_distrib,←mul_sum]
  simp only [sum_filter]
  rw [sum_comm (s:=(univ : Finset (LegPair (k+1))))]

theorem marked_drift_insert (W A : Matrix I I ℝ) (ε : ℝ) (h : Fin (k+1))
    {K : X → ℂ} (hk : ∀ p t,K (slotPerm p t)=K t) (i : J) (t : Fin k → J) :
    markedDrift W A ε h K (insertLeg h i t)=
      ∑ r,(energyDriftMatrix W r i:ℂ)*tailApprox A ε K r t := by
  rw [markedDrift,drift_insert W h hk,sum_skip_pairs]
  simp_rw [pair_drift_insert W A h _ hk]
  rw [sum_comm (s:=(univ : Finset (LegPair k)))]
  simp only [tailApprox,mul_sub,sum_sub_distrib]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl; intro r _
  rw [←mul_sum,mul_left_comm]

theorem marked_drift_pair (W A : Matrix I I ℝ) (ε : ℝ) (h : Fin (k+1))
    {H K : X → ℂ} (hh : ∀ p t,H (slotPerm p t)=H t) (hk : ∀ p t,K (slotPerm p t)=K t) :
    (∑ a,conj (H a)*markedDrift W A ε h K a)=
      tailForm (energyDriftMatrix W) (headSlices H) (tailApprox A ε K) := by
  rw [←Equiv.sum_comp (Fin.insertNthEquiv (fun _ => J) h),Fintype.sum_prod_type]
  change (∑ i,∑ t,conj (H (insertLeg h i t))*markedDrift W A ε h K (insertLeg h i t))=_
  simp_rw [insert_symmetric hh,marked_drift_insert W A ε h hk,mul_sum]
  rw [tailForm,sum_comm (s:=(univ : Finset J)) (f:=fun r i =>
    (energyDriftMatrix W r i:ℂ)*(∑ t,conj (headSlices H i t)*tailApprox A ε K r t))]
  apply sum_congr rfl; intro i _
  rw [sum_comm]
  apply sum_congr rfl; intro r _
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

/-- The j possible differentiated labels restore the factor j
after dividing the gradient pairing by j factorial. -/
theorem diagonal_drift_pair (W A : Matrix I I ℝ) (ε : ℝ)
    {H K : X → ℂ} (hh : ∀ p t,H (slotPerm p t)=H t) (hk : ∀ p t,K (slotPerm p t)=K t) :
    (∑ a,conj (H a)*diagonalDriftApprox W A ε K a)=slicedDrift W A ε H K := by
  simp_rw [diagonal_as_marked,mul_sum]
  rw [sum_comm]
  simp_rw [marked_drift_pair W A ε _ hh hk]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,slicedDrift]

end
end SlabHeat3D
