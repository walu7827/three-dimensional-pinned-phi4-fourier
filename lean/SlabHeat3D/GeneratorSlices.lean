import SlabHeat3D.DriftBudget
import SlabHeat3D.TailDriftForm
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
local notation "d" => (L+1+1:ℕ)
local notation "Y" => Fin d → J
local notation "G" => gradeGradientCost ν g (L+1)

/-- The volume factors cancel on returning to the ordinary tensor
norm in (175). Keep the whole energy vector in the square sum. -/
theorem gradient_vector_bound {b : ℕ} (hb : d≤b)
    (small : ε*Real.exp (2*gradeExponent ν g*((b:ℝ)+1)^4)≤1/10)
    {K : Y → ℂ} (hk : ∀ p t,K (slotPerm p t)=K t)
    {f : Ph → ℂ} (hf : IsGibbsGrade U γ K f) :
    ∃ p : J → Ph → ℂ,
      (∀ i,IsGibbsGrade U γ (headSlices K i) (p i) ∧
        Integrable (fun x => ‖gradientRemainder U⁻¹ d f i (p i) x‖^2) γ) ∧
      (∑ i,∫ x,‖gradientRemainder U⁻¹ d f i (p i) x‖^2 ∂γ)≤
        (ε^2*G)*cMass K := by
  obtain ⟨p,h,e⟩ := orthogonal_gradient_power hν hg he hs hb
    (grade_cost_le_twice ν g) small hk hf
  refine ⟨p,h,?_⟩
  unfold testPower at e
  rw [←sum_div,←mul_div_assoc,div_le_div_iff_of_pos_right slab_volume_pos] at e
  exact e.trans_eq (by unfold gradeGradientCost cMass; ring)

def slicePair (W : Matrix I I ℝ) (m : Measure Ph) (p q : J → Ph → ℂ) :=
  ∑ r,∑ i,(energyDriftMatrix W r i:ℂ)*(∫ x,conj (p i x)*q r x ∂m)

private theorem low_bound (u v : J → Ph → ℂ) (H K : Y → ℂ)
    (hu : ∀ i,Integrable (fun x => ‖u i x‖^2) γ)
    (hv : ∀ i,Integrable (fun x => ‖v i x‖^2) γ)
    (hi : ∀ i r,Integrable (fun x => conj (u i x)*v r x) γ)
    (pu : (∑ i,∫ x,‖u i x‖^2 ∂γ)≤(ε^2*G)*cMass H)
    (pv : (∑ i,∫ x,‖v i x‖^2 ∂γ)≤(ε^2*G)*cMass K) :
    ‖slicePair U γ u v‖≤F*(ε^2*G)*(cLength H*cLength K) := by
  have fp := zero_le_one.trans (drift_cost_one (ν:=ν) hg)
  have pos : 0≤ε^2*G := mul_nonneg (sq_nonneg _) (grade_gradient_cost_nonneg _ _ _)
  refine (integrated_array_bound fp (energy_drift_bound hν hg he hs) u v hu hv hi).trans ?_
  rw [mul_assoc F]
  apply mul_le_mul_of_nonneg_left _ fp
  refine (mul_le_mul (Real.sqrt_le_sqrt pu) (Real.sqrt_le_sqrt pv)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul pos,Real.sqrt_mul pos,mul_mul_mul_comm,←sq,Real.sq_sqrt pos]
  rfl

/-- Exact contraction of the true diagonal pairing up to the two
low vectors. The drift norm controls their contribution uniformly. -/
theorem generator_slice_estimate {b : ℕ} (hb : d≤b)
    (small : ε*Real.exp (2*gradeExponent ν g*((b:ℝ)+1)^4)≤1/10)
    {H K : Y → ℂ} (hh : ∀ p t,H (slotPerm p t)=H t) (hk : ∀ p t,K (slotPerm p t)=K t)
    {a f : Ph → ℂ} (ha : IsGibbsGrade U γ H a) (hf : IsGibbsGrade U γ K f) :
    ∃ p q : J → Ph → ℂ,
      (∀ i,IsGibbsGrade U γ (headSlices H i) (p i)) ∧
      (∀ i,IsGibbsGrade U γ (headSlices K i) (q i)) ∧
      ‖(∫ x,conj (a x)*equilibriumAction ν g ε f x ∂γ)-(d:ℂ)^2*slicePair U γ p q‖≤
        F*(ε^2*G)*(cLength H*cLength K) := by
  obtain ⟨p,hp,pu⟩ := gradient_vector_bound hν hg he hs hb small hh ha
  obtain ⟨q,hq,pv⟩ := gradient_vector_bound hν hg he hs hb small hk hf
  let u := fun i => gradientRemainder U⁻¹ d a i (p i)
  let v := fun i => gradientRemainder U⁻¹ d f i (q i)
  have split (i r) := orthogonal_gradient_split hν hg he hs hb (grade_cost_le_twice ν g)
    small hh hk ha hf i r (hp i).1 (hq r).1
  have e := (integrate_array_pair B (fun i => energyPartial U⁻¹ i a)
    (fun i => energyPartial U⁻¹ i f) (fun i r => (split i r).1)).2
  have eq : (∫ x,conj (a x)*equilibriumAction ν g ε f x ∂γ) =
      (d:ℂ)^2*slicePair U γ p q+slicePair U γ u v := by
    rw [(orthogonal_generator_pair hν hg he hs ha hf).2.2]
    unfold energyGradientPair
    rw [e]
    unfold slicePair
    simp only [mul_sum,←sum_add_distrib]
    apply sum_congr rfl; intro r _
    apply sum_congr rfl; intro i _
    rw [(split i r).2.2]
    dsimp only [u,v]
    ring
  refine ⟨p,q,fun i => (hp i).1,fun i => (hq i).1,?_⟩
  rw [eq,add_sub_cancel_left]
  exact low_bound hν hg he hs u v H K (fun i => (hp i).2) (fun i => (hq i).2)
    (fun i r => (split i r).2.1) pu pv

end
end SlabHeat3D
