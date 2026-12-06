import SlabHeat3D.UndifferentiatedPair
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

variable {Z : Type*}

private theorem skip_mem (h : Fin (k+1)) (s : LegPair k) (i : Fin k) :
    h.succAbove i ∈ (skipPair h s).val ↔ i ∈ s.val := by
  exact mem_map' h.succAboveOrderEmb.toEmbedding

/-- Filling the two other labels leaves the derivative label alone,
and on the tail agrees with filling the original pair. -/
theorem fill_skip_pair (h : Fin (k+1)) (s : LegPair k) (x : Z) (t : Fin k → Z)
    (b : Fin 2 → Z) :
    fillLegs (skipPair h s) b (insertLeg h x t ∘ restLegs (skipPair h s)) =
      insertLeg h x (fillLegs s b (t ∘ restLegs s)) := by
  funext i
  by_cases e : i=h
  · subst i
    rw [untouched_leg _ _ _ (skip_avoids h s),insert_same,insert_same]
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
  rw [insert_other]
  by_cases hj : j ∈ s.val
  · have m : j ∈ univ.map (s.val.orderEmbOfFin (leg_pair_card s)).toEmbedding := by
      rw [map_orderEmbOfFin_univ]; exact hj
    obtain ⟨l,_,eq⟩ := mem_map.mp m
    change s.val.orderEmbOfFin (leg_pair_card s) l=j at eq
    subst j
    rw [←skip_chosen,fill_chosen,fill_chosen]
  rw [untouched_leg _ _ _ (mt (skip_mem h s j).mp hj),insert_other,untouched_leg _ _ _ hj]

theorem kernel_skip_pair (A : Matrix I I ℝ) (h : Fin (k+1)) (s : LegPair k)
    (x : J) (t : Fin k → J) (b : Fin 2 → J) :
    twoLegKernel A (skipPair h s) (insertLeg h x t) b=twoLegKernel A s t b := by
  simp only [twoLegKernel,skip_chosen,insert_other]

/-- The transpose of C acts on coefficient leg h. -/
def driftLeg (W : Matrix I I ℝ) (h : Fin (k+1)) (K : X → ℂ) (a : X) :=
  ∑ r,(energyDriftMatrix W r (a h):ℂ)*K (Function.update a h r)

theorem drift_insert (W : Matrix I I ℝ) (h : Fin (k+1)) {K : X → ℂ}
    (hk : ∀ p t,K (slotPerm p t)=K t) (x : J) (t : Fin k → J) :
    driftLeg W h K (insertLeg h x t)=∑ r,(energyDriftMatrix W r x:ℂ)*headSlices K r t := by
  unfold driftLeg
  rw [insert_same]
  apply sum_congr rfl; intro r _
  have e : Function.update (insertLeg h x t) h r=insertLeg h r t := by
    funext i
    by_cases p : i=h
    · subst i; rw [Function.update_self,insert_same]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq p
    rw [Function.update_of_ne p,insert_other,insert_other]
  rw [e,insert_symmetric hk]

theorem pair_drift_insert (W A : Matrix I I ℝ) (h : Fin (k+1)) (s : LegPair k)
    {K : X → ℂ} (hk : ∀ p t,K (slotPerm p t)=K t) (x : J) (t : Fin k → J) :
    twoLegAction A (skipPair h s) (driftLeg W h K) (insertLeg h x t)=
      ∑ r,(energyDriftMatrix W r x:ℂ)*twoLegAction A s (headSlices K r) t := by
  simp only [twoLegAction,kernel_skip_pair,fill_skip_pair,drift_insert W h hk,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_left_comm _ _ _))

end
end SlabHeat3D
